{-# LANGUAGE ScopedTypeVariables #-}

module Stateforge
  ( Config (..)
  , Counterexample (..)
  , Model (..)
  , Outcome (..)
  , Result (..)
  , ReplayError (..)
  , Step (..)
  , Transition (..)
  , checkModel
  , replayCounterexample
  ) where

import Data.Foldable (foldl')
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import qualified Data.Sequence as Seq
import Data.Sequence (Seq, ViewL (..), (|>))
import qualified Data.Set as Set

-- | A transition has a stable label for readable counterexample traces.
data Transition state = Transition
  { transitionLabel :: !String
  , targetState :: !state
  }
  deriving (Eq, Show)

-- | A finite-state transition system and the safety property to check.
data Model state = Model
  { initialState :: !state
  , transitions :: state -> [Transition state]
  , invariant :: state -> Maybe String
  }

-- | Maximum number of distinct states admitted into the search.
data Config = Config
  { stateLimit :: !Int
  }
  deriving (Eq, Show)

data Outcome
  = Safe
  | ViolationFound
  | StateLimitReached
  deriving (Eq, Show)

data Step state = Step
  { stepAction :: !String
  , stepState :: !state
  }
  deriving (Eq, Show)

data Counterexample state = Counterexample
  { counterexampleInitial :: !state
  , counterexampleReason :: !String
  , counterexampleSteps :: ![Step state]
  }
  deriving (Eq, Show)

data Result state = Result
  { outcome :: !Outcome
  , discoveredStates :: !Int
  , expandedStates :: !Int
  , examinedTransitions :: !Int
  , peakFrontier :: !Int
  , counterexample :: !(Maybe (Counterexample state))
  }
  deriving (Eq, Show)

-- | Exhaustively check a finite model using deterministic breadth-first search.
--
-- States are deduplicated by 'Ord'. The transition function's list order is
-- preserved, making the selected shortest counterexample reproducible.
-- Reaching the state bound is inconclusive and never reported as 'Safe'.
checkModel :: forall state. Ord state => Config -> Model state -> Result state
checkModel config model =
  let initial = initialState model
      limit = max 1 (stateLimit config)
      initialQueue = Seq.singleton initial
      initialSeen = Set.singleton initial
      initialParents = Map.singleton initial Nothing
   in search limit initialQueue initialSeen initialParents 0 0 1
  where
    start = initialState model

    search
      :: Ord state
      => Int
      -> Seq state
      -> Set.Set state
      -> Map state (Maybe (state, String))
      -> Int
      -> Int
      -> Int
      -> Result state
    search limit queue seen parents expanded edges peak =
      case Seq.viewl queue of
        EmptyL ->
          Result Safe (Set.size seen) expanded edges peak Nothing
        current :< remaining ->
          let expanded' = expanded + 1
           in case invariant model current of
                Just reason ->
                  Result
                    ViolationFound
                    (Set.size seen)
                    expanded'
                    edges
                    peak
                    (Just (Counterexample start reason (reconstruct current parents)))
                Nothing ->
                  case enqueueSuccessors limit current (transitions model current)
                         remaining seen parents edges of
                    Left edges' ->
                      Result StateLimitReached (Set.size seen) expanded' edges' peak Nothing
                    Right (queue', seen', parents', edges') ->
                      search
                        limit
                        queue'
                        seen'
                        parents'
                        expanded'
                        edges'
                        (max peak (Seq.length queue'))

    enqueueSuccessors
      :: Ord state
      => Int
      -> state
      -> [Transition state]
      -> Seq state
      -> Set.Set state
      -> Map state (Maybe (state, String))
      -> Int
      -> Either Int (Seq state, Set.Set state, Map state (Maybe (state, String)), Int)
    enqueueSuccessors limit parent outgoing queue seen parents edges =
      foldl' addOne (Right (queue, seen, parents, edges)) outgoing
      where
        addOne (Left stoppedAt) _ = Left stoppedAt
        addOne (Right (pending, visited, predecessors, count)) transition =
          let count' = count + 1
              next = targetState transition
           in if Set.member next visited
                then Right (pending, visited, predecessors, count')
                else
                  if Set.size visited >= limit
                    then Left count'
                    else
                      Right
                        ( pending |> next
                        , Set.insert next visited
                        , Map.insert next (Just (parent, transitionLabel transition)) predecessors
                        , count'
                        )

    reconstruct
      :: Ord state
      => state
      -> Map state (Maybe (state, String))
      -> [Step state]
    reconstruct destination parents = walk destination []
      where
        walk current accumulated =
          case Map.lookup current parents of
            Just (Just (previous, action)) ->
              walk previous (Step action current : accumulated)
            _ -> accumulated

-- | Errors found while checking that a stored counterexample still replays.
data ReplayError
  = InitialStateMismatch
  | MissingTransition !Int !String
  | CounterexampleDoesNotViolate
  | ViolationReasonMismatch !String !String
  deriving (Eq, Show)

-- | Replay and validate a counterexample against the exact model.
--
-- Every action label must identify an outgoing edge to the recorded next
-- state. The final state must violate the invariant for the recorded reason.
-- This detects stale traces after a model changes.
replayCounterexample
  :: Eq state
  => Model state
  -> Counterexample state
  -> Either ReplayError state
replayCounterexample model trace
  | counterexampleInitial trace /= initialState model =
      Left InitialStateMismatch
  | otherwise = do
      finalState <- replaySteps 1 (initialState model) (counterexampleSteps trace)
      case invariant model finalState of
        Nothing -> Left CounterexampleDoesNotViolate
        Just actualReason
          | actualReason == counterexampleReason trace -> Right finalState
          | otherwise ->
              Left (ViolationReasonMismatch (counterexampleReason trace) actualReason)
  where
    replaySteps _ current [] = Right current
    replaySteps index current (step : rest) =
      case
        [ targetState edge
        | edge <- transitions model current
        , transitionLabel edge == stepAction step
        , targetState edge == stepState step
        ] of
        next : _ -> replaySteps (index + 1) next rest
        [] -> Left (MissingTransition index (stepAction step))
