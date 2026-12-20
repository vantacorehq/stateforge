{-# LANGUAGE ScopedTypeVariables #-}

module Stateforge
  ( Config (..)
  , Counterexample (..)
  , CounterexampleKind (..)
  , Model (..)
  , Outcome (..)
  , Result (..)
  , ReplayError (..)
  , Step (..)
  , Transition (..)
  , checkModel
  , checkModelWithDeadlocks
  , checkModelWithHash
  , replayCounterexample
  ) where

import Data.Foldable (foldl')
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import qualified Data.Sequence as Seq
import Data.Sequence (Seq, ViewL (..), (|>))
import qualified Data.Set as Set
import Data.Word (Word64)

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
  | DeadlockFound
  | StateLimitReached
  deriving (Eq, Show)

data Step state = Step
  { stepAction :: !String
  , stepState :: !state
  }
  deriving (Eq, Show)

data CounterexampleKind = SafetyViolation | Deadlock
  deriving (Eq, Show)

data Counterexample state = Counterexample
  { counterexampleKind :: !CounterexampleKind
  , counterexampleInitial :: !state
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


-- | Exhaustively check a model using a caller-supplied state fingerprint.
--
-- Hash buckets retain the full states and compare them for equality before
-- deduplicating. Hash collisions therefore affect performance, never results.
-- The caller must supply a deterministic fingerprint for reproducible search.
checkModelWithHash
  :: forall state. Ord state
  => (state -> Word64)
  -> Config
  -> Model state
  -> Result state
checkModelWithHash fingerprint config model =
  let initial = initialState model
      limit = max 1 (stateLimit config)
      initialQueue = Seq.singleton initial
      initialSeen = Map.singleton (fingerprint initial) (Set.singleton initial)
      initialParents = Map.singleton initial Nothing
   in search limit initialQueue initialSeen initialParents 1 0 0 1
  where
    search
      :: Int
      -> Seq state
      -> Map Word64 (Set.Set state)
      -> Map state (Maybe (state, String))
      -> Int
      -> Int
      -> Int
      -> Int
      -> Result state
    search limit queue seen parents seenCount expanded edges peak =
      case Seq.viewl queue of
        EmptyL -> Result Safe seenCount expanded edges peak Nothing
        current :< remaining ->
          let expanded' = expanded + 1
           in case invariant model current of
                Just reason ->
                  Result ViolationFound seenCount expanded' edges peak
                    (Just (Counterexample SafetyViolation (initialState model)
                      reason (reconstruct current parents)))
                Nothing ->
                  let outgoing = transitions model current
                   in case enqueue limit current outgoing remaining seen parents
                          seenCount edges of
                        Left (pending, _, count', edges') ->
                          Result StateLimitReached count' expanded' edges'
                            (max peak (Seq.length pending)) Nothing
                        Right (queue', seen', count', parents', edges') ->
                          search limit queue' seen' parents' count' expanded'
                            edges' (max peak (Seq.length queue'))
    enqueue limit parent outgoing queue seen parents seenCount edges =
      foldl' addOne (Right (queue, seen, seenCount, parents, edges)) outgoing
      where
        addOne (Left stopped) _ = Left stopped
        addOne (Right (pending, buckets, count, predecessors, examined)) edge =
          let examined' = examined + 1
              next = targetState edge
              hash = fingerprint next
              bucket = Map.findWithDefault Set.empty hash buckets
           in if Set.member next bucket
                then Right (pending, buckets, count, predecessors, examined')
                else if count >= limit
                  then Left (pending, buckets, count, examined')
                  else Right
                    ( pending |> next
                    , Map.insert hash (Set.insert next bucket) buckets
                    , count + 1
                    , Map.insert next (Just (parent, transitionLabel edge)) predecessors
                    , examined'
                    )
    reconstruct destination parents = walk destination []
      where
        walk current accumulated =
          case Map.lookup current parents of
            Just (Just (previous, action)) ->
              walk previous (Step action current : accumulated)
            _ -> accumulated

-- | Exhaustively check a finite model using deterministic breadth-first search.
--
-- States are deduplicated by 'Ord'. The transition function's list order is
-- preserved, making the selected shortest counterexample reproducible.
-- Reaching the state bound is inconclusive and never reported as 'Safe'.
checkModel :: forall state. Ord state => Config -> Model state -> Result state
checkModel = checkModelInternal False

-- | Check safety invariants and also report reachable states with no enabled
-- transitions. Ordinary terminal states remain accepted by 'checkModel'.
checkModelWithDeadlocks
  :: forall state. Ord state
  => Config
  -> Model state
  -> Result state
checkModelWithDeadlocks = checkModelInternal True

checkModelInternal
  :: forall state. Ord state
  => Bool
  -> Config
  -> Model state
  -> Result state
checkModelInternal detectDeadlocks config model =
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
                    (Just (Counterexample SafetyViolation start reason
                      (reconstruct current parents)))
                Nothing ->
                  let outgoing = transitions model current
                   in if detectDeadlocks && null outgoing
                        then
                          Result
                            DeadlockFound
                            (Set.size seen)
                            expanded'
                            edges
                            peak
                            (Just (Counterexample Deadlock start
                              "deadlock: no enabled transitions"
                              (reconstruct current parents)))
                        else case enqueueSuccessors limit current outgoing
                                  remaining seen parents edges of
                    Left (queue', seen', edges') ->
                      Result StateLimitReached (Set.size seen') expanded' edges'
                        (max peak (Seq.length queue')) Nothing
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
      -> Either (Seq state, Set.Set state, Int) (Seq state, Set.Set state, Map state (Maybe (state, String)), Int)
    enqueueSuccessors limit parent outgoing queue seen parents edges =
      foldl' addOne (Right (queue, seen, parents, edges)) outgoing
      where
        addOne (Left stopped) _ = Left stopped
        addOne (Right (pending, visited, predecessors, count)) transition =
          let count' = count + 1
              next = targetState transition
           in if Set.member next visited
                then Right (pending, visited, predecessors, count')
                else
                  if Set.size visited >= limit
                    then Left (pending, visited, count')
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
  | CounterexampleIsNotDeadlock
  | DeadlockStateViolatesInvariant !String
  | IntermediateSafetyViolation !Int !String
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
      case (invariant model (initialState model), counterexampleSteps trace) of
        (Just reason, _ : _) -> Left (IntermediateSafetyViolation 0 reason)
        _ -> pure ()
      finalState <- replaySteps 1 (initialState model) (counterexampleSteps trace)
      case counterexampleKind trace of
        SafetyViolation ->
          case invariant model finalState of
            Nothing -> Left CounterexampleDoesNotViolate
            Just actualReason
              | actualReason == counterexampleReason trace -> Right finalState
              | otherwise ->
                  Left (ViolationReasonMismatch (counterexampleReason trace) actualReason)
        Deadlock ->
          case invariant model finalState of
            Just reason -> Left (DeadlockStateViolatesInvariant reason)
            Nothing ->
              if not (null (transitions model finalState))
                then Left CounterexampleIsNotDeadlock
                else if counterexampleReason trace == "deadlock: no enabled transitions"
                  then Right finalState
                  else Left (ViolationReasonMismatch
                    (counterexampleReason trace) "deadlock: no enabled transitions")
  where
    replaySteps _ current [] = Right current
    replaySteps index current (step : rest) =
      case
        [ targetState edge
        | edge <- transitions model current
        , transitionLabel edge == stepAction step
        , targetState edge == stepState step
        ] of
        next : _
          | not (null rest) ->
              case invariant model next of
                Just reason -> Left (IntermediateSafetyViolation index reason)
                Nothing -> replaySteps (index + 1) next rest
          | otherwise -> replaySteps (index + 1) next rest
        [] -> Left (MissingTransition index (stepAction step))
