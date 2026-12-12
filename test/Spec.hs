module Main (main) where

import Control.Monad (unless)
import Stateforge

type BitState = (Bool, Bool)

main :: IO ()
main = do
  testSafeExhaustion
  testViolationTrace
  testDuplicateElimination
  testStateLimit
  putStrLn "All STATEFORGE tests passed."

assert :: String -> Bool -> IO ()
assert label condition =
  unless condition (fail ("FAILED: " ++ label))

testSafeExhaustion :: IO ()
testSafeExhaustion = do
  let model =
        Model
          { initialState = (False, False)
          , transitions = \(a, b) ->
              [Transition "set-a" (True, b) | not a]
                ++ [Transition "set-b" (a, True) | not b]
          , invariant = const Nothing
          }
      result = checkModel (Config 20) model
  assert "safe model is fully explored" (outcome result == Safe)
  assert "all four states are discovered" (discoveredStates result == 4)
  assert "all four states are expanded" (expandedStates result == 4)
  assert "no counterexample for safe model" (counterexample result == Nothing)

testViolationTrace :: IO ()
testViolationTrace = do
  let model =
        Model
          { initialState = (False, False)
          , transitions = \(a, b) ->
              [Transition "a-enters" (True, b) | not a]
                ++ [Transition "b-enters" (a, True) | not b]
          , invariant = \(a, b) ->
              if a && b then Just "mutual exclusion violated" else Nothing
          }
      result = checkModel (Config 20) model
  assert "violation is detected" (outcome result == ViolationFound)
  case counterexample result of
    Nothing -> fail "FAILED: missing counterexample"
    Just trace -> do
      assert "counterexample has shortest length" (length (counterexampleSteps trace) == 2)
      assert "counterexample ends in violating state"
        (stepState (last (counterexampleSteps trace)) == (True, True))
      assert "violation reason is retained"
        (counterexampleReason trace == "mutual exclusion violated")

testDuplicateElimination :: IO ()
testDuplicateElimination = do
  let model =
        Model
          { initialState = (0 :: Int)
          , transitions = \n ->
              case n of
                0 -> [Transition "left" 1, Transition "right" 1]
                1 -> [Transition "back" 0]
                _ -> []
          , invariant = const Nothing
          }
      result = checkModel (Config 10) model
  assert "duplicate targets are visited once" (discoveredStates result == 2)
  assert "each unique state is expanded once" (expandedStates result == 2)
  assert "all generated edges are counted" (examinedTransitions result == 3)

testStateLimit :: IO ()
testStateLimit = do
  let model =
        Model
          { initialState = (0 :: Int)
          , transitions = \n -> [Transition ("increment-" ++ show n) (n + 1)]
          , invariant = const Nothing
          }
      result = checkModel (Config 3) model
  assert "state bound is inconclusive" (outcome result == StateLimitReached)
  assert "bound never reports safety" (outcome result /= Safe)
  assert "exactly the configured number of states are admitted"
    (discoveredStates result == 3)
