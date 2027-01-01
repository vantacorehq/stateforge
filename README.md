# STATEFORGE

[![CI](https://github.com/vantacorehq/stateforge/actions/workflows/ci.yml/badge.svg)](https://github.com/vantacorehq/stateforge/actions/workflows/ci.yml) ![Haskell](https://img.shields.io/badge/Haskell-GHC-5D4F85?logo=haskell&logoColor=white) ![License: BSD-3-Clause](https://img.shields.io/badge/License-BSD--3--Clause-4B7F52)

<p align="center">
  <img src="docs/architecture.svg" alt="Explicit-state model checking" width="100%">
</p>
A deterministic state-space model checker for finite-state distributed systems, written in Haskell.

STATEFORGE explores reachable states breadth-first, checks safety invariants, deduplicates equivalent states, and reconstructs a shortest counterexample trace when a violation is found.

## Capabilities

- Breadth-first exploration of finite transition systems.
- Global state deduplication using ordered state keys, with an optional caller-supplied 64-bit fingerprint index that verifies full state equality inside collision buckets.
- Safety invariant checks with explanatory violations.
- Shortest counterexample reconstruction under BFS ordering.
- A hard state limit that reports an inconclusive result instead of claiming safety.
- Optional deadlock detection for reachable states with no enabled transitions.
- Replayable deadlock traces that are rejected when transitions or safety invariants change.
- Deterministic exploration when transitions are returned deterministically.
- Metrics: discovered states, expanded states, transitions, and peak frontier.

## Build

Requirements: GHC 9.2+ and Cabal 3.8+.

```sh
cabal build all
cabal test all
cabal run stateforge
```

## Example

The executable checks two independent models: a deliberately flawed two-node lock protocol, where both nodes can believe they acquired a shared lock, and a stalled-worker model that demonstrates reachable deadlock detection.

```text
Outcome: ViolationFound
Counterexample:
  initial: (False,False)
  1. node-a-acquires -> (True,False)
  2. node-b-acquires -> (True,True)
  violation: both nodes believe they hold the lock
```

The safety trace is minimal in number of transitions because exploration uses breadth-first search. The executable then runs deadlock mode against a second model and reports the stalled terminal state.


## Reproducible benchmark

Run the benchmark locally with:

```sh
cabal bench stateforge-bench --benchmark-options="50000"
```

The benchmark compares the ordered-state index with the optional fingerprint-bucket index on the same deterministic linear transition system. It performs two warm-up runs and 101 measured runs per strategy, reports p50 and p99 process CPU time, and prints the compiler, operating system, architecture, runtime capabilities, and logical processor count. The CI workflow runs the same benchmark at 25,000 states. Results are environment-specific; compare runs on the same machine and toolchain rather than treating one CI timing as a universal performance claim.

## Library API

Construct a `Model` from an initial state, a transition function, and an invariant, then call `checkModel (Config { stateLimit = 100000 }) model`. Use `checkModelWithDeadlocks` when terminal states should be treated as deadlocks; ordinary `checkModel` continues to allow intentional terminal states.

An invariant returns `Nothing` for a valid state or `Just reason` for a violation. The result distinguishes:

- `Safe`: the reachable state space was fully explored.
- `ViolationFound`: an invariant violation and counterexample were found.
- `DeadlockFound`: deadlock mode found a reachable state with no enabled transitions.
- `StateLimitReached`: exploration stopped at the configured bound; safety is **not** established.

States must have an `Ord` instance. Equivalent states must compare equal for deduplication to be sound. `checkModelWithHash fingerprint config model` allows a deterministic 64-bit fingerprint to select a bucket; the explorer still compares complete states inside each bucket, so hash collisions cannot merge distinct states. A poor fingerprint can reduce performance, but cannot change the explored state graph.

## Correctness contract

STATEFORGE verifies safety properties over the transition system supplied by the model. It does not prove that the model faithfully represents an external implementation. A `Safe` result means every reachable state in that finite model satisfies the supplied invariant; it is not a proof of liveness or unbounded-system correctness.

Transition ordering is preserved. Given a deterministic transition function, BFS and counterexample selection are reproducible.

## Development

```sh
cabal test all
cabal run stateforge
```

The test suite covers safe exhaustion, invariant failure, shortest-trace reconstruction, duplicate-state elimination, bounded exploration, stale-trace rejection, deadlock detection and replay, a 5,001-state exhaustive traversal, and forced fingerprint collisions to verify collision-safe deduplication. Counterexample replay checks that every recorded action still exists and reaches the recorded state, then confirms that the final invariant violation and reason still match the model.
