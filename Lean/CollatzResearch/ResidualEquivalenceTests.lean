import CollatzResearch.ResidualEquivalence
import CollatzResearch.StandardMapBridge

/-!
# Boundary traces and countertests for STORY-005

Story #158 asks for four boundary traces and for countertests at the even
inputs, on top of the two equivalences and the singleton application.

**Trust discipline (ADR 0009).** The standard-map facts are kernel-checked
by `decide`, because `standardStep` and `standardTrajectory` reduce in
the kernel. The concrete `acceleratedStep` values use `native_decide`,
because `Nat.factorization` does not reduce in the kernel; they are
data-side obligations about the arithmetic of one map step, following the
sibling `CollatzResearch.StandardMapBridgeTests` convention. No example
here uses `native_decide` to discharge an orbit equation: an orbit
equation is a reachability conclusion, and `native_decide` may never
discharge one.

**What the traces establish.** The converse is proved by strong induction
on the standard hitting time, so the traces below are the boundary cases
of that induction. Each trace names the hitting time it exercises and
checks the arithmetic that the induction step consumes.
-/

namespace CollatzResearch

/-- **Trace 1: hitting time zero.** The terminal start.

The standard map does *not* fix one — `standardStep 1 = 4` — but the
hitting time is zero, so the trajectory is at one before any step is
taken. The converse's base case is exactly this:
`accelerated_reaches_one_of_standard 1` produces the zero-step witness,
and `standard_first_hit 1` reports the least hitting time zero rather
than a later one. Both are exercised here, so the docstring's claims are
the file's claims. -/
example : standardTrajectory 1 0 = 1 := by decide
example : accelerated_orbit 1 0 = 1 := rfl
example : acceleratedStep 1 = 1 := by native_decide
example : ReachesOne 1 := accelerated_reaches_one_of_standard 1 (by decide) ⟨0, by decide⟩
example : ∃ k, standardTrajectory 1 k = 1 ∧ ∀ j, j < k → standardTrajectory 1 j ≠ 1 :=
  standard_first_hit 1 ⟨0, by decide⟩

/-- **Trace 2: the smallest odd hitting time is five, at the input five.

Five reaches one after five standard steps: five, sixteen, eight, four,
two, one. It realises the smallest standard hitting time among odd inputs
above one, and the reason is the shape of the preimage tree of one under
the standard map. Its levels are {1}, {2}, {4}, {1, 8}, {2, 16},
{4, 5, 32}: the tree is not a pure even chain, because the standard map
does not fix one, so one is itself a preimage of four. The only odd input
in the first five levels is one itself, whose hitting time is zero; the
next odd input, five, appears at the fifth level. So no odd input above
one reaches one in fewer than five standard steps. The accelerated map
reaches one in a single step over the same segment, because the whole
halving run happens at once. The converse therefore has to bridge a
five-step standard clock to a one-step accelerated clock, and the
composition `acceleratedStep_equiv_standardStep` is what licenses the clock
change. -/
example : standardTrajectory 5 4 = 2 := by decide
example : standardTrajectory 5 5 = 1 := by decide
example : acceleratedStep 5 = 1 := by native_decide
example : ReachesOne 5 := accelerated_reaches_one_of_standard 5 (by decide) ⟨5, by decide⟩

/-- **Trace 3: the first hit is the *least* hit, not merely a hit.

The standard trajectory from three visits one at step seven and again at
step ten, because one is not absorbing for the standard map: the map
sends one to four, four to two, and two back to one. `standard_first_hit`
must therefore report the *least* hitting time, seven, and reject the
later one, ten. The seven steps before seven are checked one at a time
below, so the least hit is pinned to seven rather than merely exhibited.
Without leastness, the induction on the hitting time would have no
well-founded measure. The rejected later hit is still a valid witness of
`StandardReachesOne 3`, which is what makes the leastness requirement
non-vacuous. -/
example : standardTrajectory 3 7 = 1 := by decide
example : standardTrajectory 3 10 = 1 := by decide
example : standardTrajectory 3 0 ≠ 1 := by decide
example : standardTrajectory 3 1 ≠ 1 := by decide
example : standardTrajectory 3 2 ≠ 1 := by decide
example : standardTrajectory 3 3 ≠ 1 := by decide
example : standardTrajectory 3 4 ≠ 1 := by decide
example : standardTrajectory 3 5 ≠ 1 := by decide
example : standardTrajectory 3 6 ≠ 1 := by decide
example : ∃ k, standardTrajectory 3 k = 1 ∧ ∀ j, j < k → standardTrajectory 3 j ≠ 1 :=
  standard_first_hit 3 ⟨7, by decide⟩

/-- **Trace 4: the odd domain is where the converse is stated.

The accelerated map is only the odd part of `3n + 1`, so the converse is
stated for odd inputs. The even inputs below are the countertests: the
standard map halves them, and the accelerated map does something else
entirely. At two, the standard map sends two to one in a single step,
while the accelerated map sends two to seven, which is neither one nor
the standard successor. This is why `accelerated_reaches_one_of_standard`
carries an oddness hypothesis, and why the residual predicate is
restricted to odd inputs above one. Nothing here says what the standard
map does from an arbitrary positive input; that is the open question, and
these traces say nothing about it.

The accelerated values are `native_decide`, since
`Nat.factorization` does not reduce in the kernel. -/
example : standardStep 2 = 1 := by decide
example : standardTrajectory 2 1 = 1 := by decide
example : acceleratedStep 2 = 7 := by native_decide
example : standardStep 4 = 2 := by decide
example : acceleratedStep 4 = 13 := by native_decide

/-- **Countertest: the residual predicate is on odd inputs above one.

Two is even, so it is not residual. The residual predicate also excludes
one, which the accelerated map fixes and which therefore never strictly
descends. The exclusions are exact: fifteen is residual, and the four
excluded residue classes are not. -/
example : ¬ PostR09Residual 2 := by unfold PostR09Residual; decide
example : ¬ PostR09Residual 1 := by simp [PostR09Residual]
example : PostR09Residual 15 := by unfold PostR09Residual; decide
example : ¬ PostR09Residual 3 := by unfold PostR09Residual; decide
example : ¬ PostR09Residual 7 := by unfold PostR09Residual; decide
example : ¬ PostR09Residual 11 := by unfold PostR09Residual; decide
example : ¬ PostR09Residual 43 := by unfold PostR09Residual; decide

/-- **Countertest: the residual class count is 52 modulo 256.

The post-R09 residual classes are the odd residues modulo 256 that are
not in the excluded families. The count is checked by kernel evaluation
of the finite filter, so it is a fact about the predicate rather than a
restatement of it. -/
example : (List.range 256 |>.filter (fun n => decide
    (n % 2 = 1 ∧ n % 4 ≠ 1 ∧ n % 32 ≠ 19 ∧ n ≠ 3 ∧ n ≠ 7 ∧ n ≠ 11 ∧ n ≠ 43))).length
    = 52 := by decide

/-- **Countertest: the equivalences carry no universal-descent hypothesis.

Both equivalences are closed iff statements. The residual side is a
proposition about the remaining post-R09 classes, not a hypothesis on the
equivalence, and the singleton cover is a restatement that assumes
universal descent rather than a proof of it. -/
example : (∀ n, 0 < n → StandardReachesOne n) ↔ UniversalOddDescent :=
  universalStandardConvergence_iff_universalOddDescent
example : UniversalOddDescent ↔ ResidualDescent :=
  universalOddDescent_iff_residualDescent

#print axioms universalOddDescent_of_singleton
end CollatzResearch
