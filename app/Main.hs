module Main (main) where

import Stateforge

type LockState = (Bool, Bool)

stalledWorkerModel :: Model String
stalledWorkerModel =
  Model
    { initialState = "queued"
    , transitions = \state ->
        [Transition "worker-stalls" "stalled" | state == "queued"]
    , invariant = const Nothing
    }

brokenLockModel :: Model LockState
brokenLockModel =
  Model
    { initialState = (False, False)
    , transitions = next
    , invariant = safety
    }
  where
    next (nodeA, nodeB) =
      [ Transition "node-a-acquires" (True, nodeB) | not nodeA ]
        ++ [ Transition "node-b-acquires" (nodeA, True) | not nodeB ]

    safety (nodeA, nodeB)
      | nodeA && nodeB = Just "both nodes believe they hold the lock"
      | otherwise = Nothing

main :: IO ()
main = do
  let result = checkModel (Config {stateLimit = 1000}) brokenLockModel
  putStrLn ("Outcome: " ++ show (outcome result))
  putStrLn ("Discovered states: " ++ show (discoveredStates result))
  putStrLn ("Expanded states: " ++ show (expandedStates result))
  putStrLn ("Examined transitions: " ++ show (examinedTransitions result))
  putStrLn ("Peak frontier: " ++ show (peakFrontier result))
  case counterexample result of
    Nothing -> pure ()
    Just trace -> do
      putStrLn "Counterexample:"
      putStrLn ("  initial: " ++ show (counterexampleInitial trace))
      mapM_ printStep (zip [1 :: Int ..] (counterexampleSteps trace))
      putStrLn ("  violation: " ++ counterexampleReason trace)

  let deadlockResult =
        checkModelWithDeadlocks (Config {stateLimit = 1000}) stalledWorkerModel
  putStrLn ("Deadlock analysis: " ++ show (outcome deadlockResult))
  case counterexample deadlockResult of
    Nothing -> pure ()
    Just trace -> do
      putStrLn ("  terminal state: " ++ show (lastState trace))
      putStrLn ("  trace length: " ++ show (length (counterexampleSteps trace)))
  where
    lastState trace =
      case reverse (counterexampleSteps trace) of
        step : _ -> stepState step
        [] -> counterexampleInitial trace
    printStep (index, step) =
      putStrLn
        ( "  " ++ show index ++ ". " ++ stepAction step
            ++ " -> " ++ show (stepState step)
        )
