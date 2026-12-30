module Main (main) where

import Control.Exception (evaluate)
import Data.Bits (shiftR, xor)
import Data.List (sort)
import Data.Word (Word64)
import GHC.Conc (getNumCapabilities, getNumProcessors)
import System.CPUTime (getCPUTime)
import System.Environment (getArgs)
import System.Info (arch, compilerName, compilerVersion, os)
import Text.Printf (printf)
import Text.Read (readMaybe)
import Stateforge

main :: IO ()
main = do
  args <- getArgs
  states <- case args of
    [] -> pure 50000
    [value] ->
      case readMaybe value of
        Just count | count >= 2 && count < maxBound -> pure count
        _ -> fail "usage: stateforge-bench [state-count>=2]"
    _ -> fail "usage: stateforge-bench [state-count>=2]"
  let model = linearModel (states - 1)
      config = Config (states + 1)
  putStrLn "benchmark=stateforge-linear-state-space"
  printf "states_requested=%d\n" states
  printf "compiler=%s-%s\n" compilerName (show compilerVersion)
  printf "os=%s\narchitecture=%s\n" os arch
  capabilities <- getNumCapabilities
  processors <- getNumProcessors
  printf "runtime_capabilities=%d\n" capabilities
  printf "logical_processors=%d\n" processors
  putStrLn "timer=process_cpu_time"
  measure "ordered-map" (pure (checkModel config model)) states
  measure "fingerprint-index"
    (pure (checkModelWithHash fingerprint config model)) states

measure :: String -> IO (Result Int) -> Int -> IO ()
measure label action states = do
  mapM_ (\_ -> run action states) [1 .. (2 :: Int)]
  samples <- mapM (\_ -> timed action states) [1 .. (101 :: Int)]
  let ordered = sort samples
      median = ordered !! 50
      p99 = ordered !! 100
      statesPerSecond = fromIntegral states * 1.0e12 / median
      statesPerSecondAtP99 = fromIntegral states * 1.0e12 / p99
  printf "strategy=%s p50_ms=%.3f p99_ms=%.3f states_per_second_p50=%.0f states_per_second_at_p99=%.0f\\n"
    label (median / 1.0e9) (p99 / 1.0e9) statesPerSecond statesPerSecondAtP99

run :: IO (Result Int) -> Int -> IO ()
run action expectedStates = do
  result <- action
  _ <- evaluate
    ( discoveredStates result + expandedStates result
        + examinedTransitions result + outcomeScore (outcome result)
    )
  if outcome result /= Safe
      || discoveredStates result /= expectedStates
      || expandedStates result /= expectedStates
      || examinedTransitions result /= expectedStates - 1
    then fail "benchmark model did not exhaust the expected linear state space"
    else pure ()
  where
    outcomeScore Safe = 0
    outcomeScore _ = 1

timed :: IO (Result Int) -> Int -> IO Double
timed action expectedStates = do
  start <- getCPUTime
  run action expectedStates
  end <- getCPUTime
  pure (fromIntegral (end - start))

linearModel :: Int -> Model Int
linearModel limit =
  Model
    { initialState = 0
    , transitions = \state ->
        [Transition "advance" (state + 1) | state < limit]
    , invariant = const Nothing
    }

fingerprint :: Int -> Word64
fingerprint value =
  let x = fromIntegral value :: Word64
      mixed1 = xor x (shiftR x 30) * 0xbf58476d1ce4e5b9
      mixed2 = xor mixed1 (shiftR mixed1 27) * 0x94d049bb133111eb
   in xor mixed2 (shiftR mixed2 31)
