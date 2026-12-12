module Main (main) where

import Stateforge

type LockState = (Bool, Bool)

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
  where
    printStep (index, step) =
      putStrLn
        ( "  " ++ show index ++ ". " ++ stepAction step
            ++ " -> " ++ show (stepState step)
        )
