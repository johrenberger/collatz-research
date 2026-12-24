import CollatzResearch.Affine
import CollatzResearch.Basic
import CollatzResearch.DescentWitness
import CollatzResearch.Dynamics
import CollatzResearch.Equivalence
import CollatzResearch.Residues
-- Story R02: the standard-map boundary (odd-domain accelerated map versus
-- the standard Collatz map). Root-imported so `make ci` and `lake build`
-- validate the bridge theorem and its regression module on every run.
import CollatzResearch.StandardMapBridge
import CollatzResearch.StandardMapBridgeTests

-- Story R03: the descent-to-convergence reduction. Root-imported so
-- `make ci` and `lake build` validate the reduction, its boundary tests,
-- and the axiom audit on every run.
import CollatzResearch.DescentToConvergence
import CollatzResearch.DescentToConvergenceTests

-- Story R04: arithmetic step witnesses without native evaluation. Root-imported
-- so `make ci` and `lake build` validate the generic arithmetic-to-step
-- bridge, the generated concrete traces, and the rejection tests on every
-- run.
import CollatzResearch.ArithmeticWitness
import CollatzResearch.ArithmeticWitnessTraces
import CollatzResearch.ArithmeticWitnessTests

-- Story: extend default `lake build` coverage to the Q5 + bounded-input
-- infrastructure. These modules were previously only exercised by
-- conditional Lean CI jobs ("when present"); making them root imports
-- ensures `make ci` and `lake build` validate them every run.
--
-- Story #1b (PR #80) attempted to bring the 3 remaining orphans up to
-- Lean 4 v4.33.0 + current Mathlib, but the cascade exceeded the
-- controller's "same strategy × 2 failed → BLOCK" budget (RCS >> 12)
-- and was formally escalated. See
-- `.openclaw/diagnostics/story-q5-root-import-coverage/escalation-001.md`
-- for the full diagnostic. **Story #1c** is the follow-up rewrite work
-- packet (partial rewrite of `BoundedInputCertificateParser.lean` against
-- current Mathlib + Lean 4 v4.33.0 idioms). Until that lands, these
-- 3 modules stay on the conditional-CI path. The parser-fixup commits
-- from PR #80 are kept as defensive hygiene (they help conditional CI
-- even without root-import).
--
-- Story #1c repairs `BoundedInputCertificateParser.lean` for Lean 4.33.0,
-- so the parser and its test module are root imports below and are inside
-- the trusted chain. The escalation's diagnosis was wrong: the blocker was
-- term-level `let (x, y) ← e` (a parse error in Lean 4.33), not the
-- `mutual` block. `EquivalenceHelpersTests` is the one orphan that stays
-- outside the root import.
import CollatzResearch.CoverageTree
import CollatzResearch.BoundedInputCertificateData
import CollatzResearch.Q5Integration
import CollatzResearch.Q5RoutingPartition
import CollatzResearch.Q5BoundedInputBridge
import CollatzResearch.BoundedInputCertificateTree
import CollatzResearch.Q5Stage4Subproofs
import CollatzResearch.Q5VerifierTests
import CollatzResearch.Q5IntegrationTests
import CollatzResearch.Q5RoutingPartitionTests
import CollatzResearch.Q5Stage4Tests
import CollatzResearch.LeafClaimTests
import CollatzResearch.FiniteOrbitClaimTests
import CollatzResearch.CoverageTreeOrbitTests
import CollatzResearch.ReachabilityEvidenceTierTests
import CollatzResearch.DynamicsHelpersTests
import CollatzResearch.BoundedInputCertificateParser
import CollatzResearch.BoundedInputCertificateParserTests

-- Story R05: the fixed-depth descent obstruction. Root-imported so `make ci`
-- and `lake build` validate the ascent family, the closed form, and the
-- obstruction on every run.
import CollatzResearch.FixedDepthDescent
import CollatzResearch.FixedDepthDescentTests

-- Story R06: the branch-word trajectory semantics. Root-imported so `make ci`
-- and `lake build` validate the bridge between the symbolic word executor
-- and the accelerated trajectory, the exact closed form, the descent
-- criteria, and their regression tests on every run.
import CollatzResearch.BranchWordSemantics
import CollatzResearch.BranchWordSemanticsTests

-- Story R07: inductive residue-family descent and regression tests.
import CollatzResearch.FamilyDescent
import CollatzResearch.FamilyDescentTests

-- Story R08: baseline residue-family descent suite and tests.
import CollatzResearch.ResidueFamilySuite
import CollatzResearch.ResidueFamilySuiteTests

-- Story R09: replay the explicitly promoted residue family.
import CollatzResearch.R09Replay
import CollatzResearch.R09ReplayTests

-- Story R10: unbounded parameterized ascent macro-step and regression tests.
import CollatzResearch.AscentMacro
import CollatzResearch.AscentMacroTests

-- Story R12: a formal obstruction to the R11-state ranking approach.
import CollatzResearch.R12Obstruction
import CollatzResearch.R12ObstructionTests

import CollatzResearch.ResidualEquivalence
import CollatzResearch.ResidualEquivalenceTests
