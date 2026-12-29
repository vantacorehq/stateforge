module Main (main) where

import Control.Monad (unless)
import Data.Bits (testBit)
import Data.List (foldl')
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Word (Word64)
import Stateforge

main :: IO ()
main = do
  testSafeExhaustion
  testViolationTrace
  testDuplicateElimination
  testStateLimit
  testStateLimitCountsAdmittedBranches
  testCounterexampleReplay
  testReplayStopsAtFirstViolation
  testLargeStateSpace
  testDeadlockDetection
  testHashCollisionSafety
  testHashCollisionScale
  testHashStateLimitFrontier
  testInitialStateViolation
  testExhaustiveSmallGraphs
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

testCounterexampleReplay :: IO ()
testCounterexampleReplay = do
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
  case counterexample result of
    Nothing -> fail "FAILED: replay fixture has no counterexample"
    Just trace -> do
      assert "generated counterexample replays to violation"
        (replayCounterexample model trace == Right (True, True))
      let altered = trace
            { counterexampleSteps =
                [Step "not-a-real-transition" (True, False)]
            }
      assert "replay rejects a stale or modified action"
        (case replayCounterexample model altered of
           Left (MissingTransition 1 "not-a-real-transition") -> True
           _ -> False)
      let changedModel = model
            { invariant = const Nothing }
      assert "replay rejects a trace after invariant changes"
        (replayCounterexample changedModel trace == Left CounterexampleDoesNotViolate)

testReplayStopsAtFirstViolation :: IO ()
testReplayStopsAtFirstViolation = do
  let model =
        Model
          { initialState = (0 :: Int)
          , transitions = \n ->
              case n of
                0 -> [Transition "enter-unsafe" 1]
                1 -> [Transition "continue-unsafe" 2]
                _ -> []
          , invariant = \n ->
              if n == 1 || n == 2 then Just "unsafe state" else Nothing
          }
      trace =
        Counterexample
          { counterexampleKind = SafetyViolation
          , counterexampleInitial = 0
          , counterexampleReason = "unsafe state"
          , counterexampleSteps =
              [ Step "enter-unsafe" 1
              , Step "continue-unsafe" 2
              ]
          }
  assert "replay rejects a trace that continues after its first violation"
    (replayCounterexample model trace == Left (IntermediateSafetyViolation 1 "unsafe state"))

testLargeStateSpace :: IO ()
testLargeStateSpace = do
  let model =
        Model
          { initialState = (0 :: Int)
          , transitions = \n ->
              if n < 5000 then [Transition "advance" (n + 1)] else []
          , invariant = const Nothing
          }
      result = checkModel (Config 5001) model
  assert "large finite chain is exhaustively checked" (outcome result == Safe)
  assert "large chain discovers each state exactly once"
    (discoveredStates result == 5001)
  assert "large chain expands every reachable state"
    (expandedStates result == 5001)
  assert "large chain counts each edge"
    (examinedTransitions result == 5000)
  assert "single-successor traversal has a one-state frontier"
    (peakFrontier result == 1)

testDeadlockDetection :: IO ()
testDeadlockDetection = do
  let model =
        Model
          { initialState = (0 :: Int)
          , transitions = \n ->
              if n == 0 then [Transition "finish" 1] else []
          , invariant = const Nothing
          }
      ordinary = checkModel (Config 10) model
      checked = checkModelWithDeadlocks (Config 10) model
  assert "ordinary safety checking permits intentional terminal states"
    (outcome ordinary == Safe)
  assert "deadlock mode identifies a reachable terminal state"
    (outcome checked == DeadlockFound)
  case counterexample checked of
    Nothing -> fail "FAILED: missing deadlock trace"
    Just trace -> do
      assert "deadlock trace reaches terminal state"
        (map stepState (counterexampleSteps trace) == [1])
      assert "deadlock trace is replayable"
        (replayCounterexample model trace == Right 1)
      let repaired = model
            { transitions = \n ->
                if n == 0 then [Transition "finish" 1]
                else [Transition "recover" 2]
            }
      assert "replay rejects a trace after deadlock is repaired"
        (replayCounterexample repaired trace == Left CounterexampleIsNotDeadlock)
      let newlyUnsafe = model
            { invariant = \n ->
                if n == 1 then Just "terminal state violates safety" else Nothing
            }
      assert "deadlock replay rejects a terminal state that now violates an invariant"
        (replayCounterexample newlyUnsafe trace
          == Left (DeadlockStateViolatesInvariant "terminal state violates safety"))

testHashCollisionSafety :: IO ()
testHashCollisionSafety = do
  let model =
        Model
          { initialState = (0 :: Int)
          , transitions = \n ->
              case n of
                0 -> [Transition "to-one" 1, Transition "to-two" 2]
                1 -> [Transition "to-three" 3]
                2 -> [Transition "to-three" 3]
                3 -> [Transition "cycle" 0]
                _ -> []
          , invariant = const Nothing
          }
      hashed = checkModelWithHash (const 0) (Config 10) model
      ordered = checkModel (Config 10) model
  assert "colliding fingerprints never merge distinct states"
    (outcome hashed == Safe && discoveredStates hashed == 4)
  assert "collision-safe index expands every distinct state once"
    (expandedStates hashed == 4)
  assert "collision-safe index preserves every generated edge"
    (examinedTransitions hashed == 5)
  assert "custom fingerprint search agrees with ordered search"
    (outcome hashed == outcome ordered
      && discoveredStates hashed == discoveredStates ordered)

testStateLimitCountsAdmittedBranches :: IO ()
testStateLimitCountsAdmittedBranches = do
  let model =
        Model
          { initialState = (0 :: Int)
          , transitions = \n ->
              if n == 0
                then [ Transition "one" 1
                     , Transition "two" 2
                     , Transition "three" 3
                     , Transition "four" 4
                     ]
                else []
          , invariant = const Nothing
          }
      result = checkModel (Config 3) model
  assert "branching state limit is inconclusive"
    (outcome result == StateLimitReached)
  assert "states admitted before the limit are counted"
    (discoveredStates result == 3)
  assert "frontier retains states admitted before the limit"
    (peakFrontier result == 2)
  assert "the transition that reaches the limit is counted as examined"
    (examinedTransitions result == 3)

testHashCollisionScale :: IO ()
testHashCollisionScale = do
  let finalState = 5000 :: Int
      model =
        Model
          { initialState = 0
          , transitions = \n ->
              if n < finalState then [Transition "advance" (n + 1)] else []
          , invariant = const Nothing
          }
      result = checkModelWithHash (const 7) (Config (finalState + 1)) model
  assert "large collision bucket remains exhaustive"
    (outcome result == Safe)
  assert "large collision bucket retains every distinct state"
    (discoveredStates result == finalState + 1)
  assert "large collision bucket expands every state"
    (expandedStates result == finalState + 1)

testHashStateLimitFrontier :: IO ()
testHashStateLimitFrontier = do
  let model =
        Model
          { initialState = (0 :: Int)
          , transitions = \n ->
              if n == 0
                then [ Transition "one" 1
                     , Transition "two" 2
                     , Transition "three" 3
                     , Transition "four" 4
                     ]
                else []
          , invariant = const Nothing
          }
      result = checkModelWithHash (const 0) (Config 3) model
  assert "hash-indexed search reports an inconclusive bound"
    (outcome result == StateLimitReached)
  assert "hash-indexed search counts admitted states"
    (discoveredStates result == 3)
  assert "hash-indexed search retains its pending frontier"
    (peakFrontier result == 2)
  assert "hash-indexed search counts the transition reaching the bound"
    (examinedTransitions result == 3)

testInitialStateViolation :: IO ()
testInitialStateViolation = do
  let model =
        Model
          { initialState = (0 :: Int)
          , transitions = const []
          , invariant = \state ->
              if state == 0 then Just "initial state is invalid" else Nothing
          }
      ordinary = checkModel (Config 0) model
      hashed = checkModelWithHash (fromIntegral :: Int -> Word64) (Config 0) model
  assert "initial invariant violation is checked even at a zero state limit"
    (outcome ordinary == ViolationFound && discoveredStates ordinary == 1)
  assert "hash-indexed search checks the initial invariant"
    (outcome hashed == ViolationFound && discoveredStates hashed == 1)
  case counterexample ordinary of
    Nothing -> fail "FAILED: missing initial-state counterexample"
    Just trace -> do
      assert "initial-state counterexample has no transitions"
        (null (counterexampleSteps trace))
      assert "zero-step initial-state counterexample replays"
        (replayCounterexample model trace == Right 0)


testExhaustiveSmallGraphs :: IO ()
testExhaustiveSmallGraphs = do
  let cases =
        [ (edgeMask, badMask, initial)
        | edgeMask <- [0 .. 511]
        , badMask <- [0 .. 7]
        , initial <- [0 .. 2]
        ]
  mapM_ check cases
  where
    check (edgeMask, badMask, initial) = do
      let model =
            Model
              { initialState = initial
              , transitions = \source ->
                  [ Transition (show source ++ "->" ++ show target) target
                  | target <- [0 .. 2]
                  , testBit edgeMask (source * 3 + target)
                  ]
              , invariant = \state ->
                  if testBit badMask state
                    then Just ("bad-" ++ show state)
                    else Nothing
              }
          expected = referenceBfs edgeMask badMask initial
          actual = checkModel (Config 3) model
          actualDepth = fmap (length . counterexampleSteps) (counterexample actual)
      assert "exhaustive 3-state graph outcome matches independent BFS oracle"
        (outcome actual == fst expected)
      assert "exhaustive 3-state graph shortest counterexample depth matches oracle"
        (actualDepth == snd expected)

referenceBfs :: Int -> Int -> Int -> (Outcome, Maybe Int)
referenceBfs edgeMask badMask initial =
  go [initial] (Set.singleton initial) Map.empty
  where
    targets source =
      [ target
      | target <- [0 .. 2]
      , testBit edgeMask (source * 3 + target)
      ]

    go [] _ _ = (Safe, Nothing)
    go (current : remaining) visited parents
      | testBit badMask current =
          (ViolationFound, Just (distance current parents))
      | otherwise =
          let (queue', visited', parents') =
                foldl' (enqueue current) (remaining, visited, parents) (targets current)
           in go queue' visited' parents'

    enqueue parent (queue, visited, parents) next
      | Set.member next visited = (queue, visited, parents)
      | otherwise =
          ( queue ++ [next]
          , Set.insert next visited
          , Map.insert next (Just parent) parents
          )

    distance current parents =
      case Map.lookup current parents of
        Just (Just parent) -> 1 + distance parent parents
        _ -> 0
