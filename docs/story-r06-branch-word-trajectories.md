# Story R06 — branch words, canonical trajectories, and exact affine identities

## The problem this closes

The repository carried two executors and had never connected them.

`CollatzResearch.Affine` defines the **symbolic** one: a branch word is
a list of positive two-adic valuations, `BranchWord.appliesTo` says when
the word is valid for an input, `BranchWord.execute` runs it, and
`BranchWord.toAffine` records the affine map the word induces. Its
algebra is exact: `AffineMap.comp_apply_eq` and
`BranchWord.execute_eq_toAffine_apply` are kernel-clean theorems.

`CollatzResearch.Basic` defines the **dynamic** one: the accelerated map
`acceleratedStep n = (3n + 1) / 2^{ν₂(3n+1)}` and its iteration
`trajectory`.

Nothing in the repository said that the symbolic executor and the dynamic
orbit agree, so the affine algebra certified a *separate* computation from
the one the orbit performs. R06 closes that gap, and then uses it to
compute the affine coefficients exactly rather than leaving them as
opaque integers.

The gap is what R04 and R05 left open. R04 made the *arithmetic* side
exact (a step witness determines the accelerated step), and R05 showed
that no fixed depth bounds the first descent. Neither needed the word
semantics to be connected to the orbit; R06 is where that connection is
made and where the word's own coefficients are pinned down.

## The exact propositions

### The word executor and the orbit are the same computation

`BranchWord.execute_eq_trajectory : BranchWord.appliesTo word n →
BranchWord.execute word n = trajectory n word.length`.

Under `appliesTo` the word records the *exact* valuation of every step,
so the word's step and the accelerated step are the same division. The
intermediate values stay positive and odd because the recorded exponent is
the whole two-adic part of `3n + 1`: the quotient is the odd part, and
the word's own hypothesis supplies the oddness of the next state. No
extra hypothesis is needed and none is silently assumed.

The supporting shift lemma `trajectory_acceleratedStep_shift` states that
a trajectory that starts one accelerated step later is the original
trajectory shifted by one step. That is the reindexing that lets a word be
read as a *prefix* of an orbit rather than as a parallel computation.

### The affine coefficients are exact

| Coefficient | Statement |
|---|---|
| numerator | `BranchWord.toAffine_a : (toAffine word).a = (3 ^ word.length : ℤ)` |
| denominator | `BranchWord.toAffine_k : (toAffine word).k = BranchWord.valuationSum word` |
| offset | `BranchWord.toAffine_b : (toAffine word).b = (BranchWord.offset word : ℤ)` |

where `BranchWord.valuationSum` is the sum of the word's valuations and
`BranchWord.offset` is the constant term the word accumulates. The
offset is nonnegative (`BranchWord.toAffine_b_nonneg`), so the induced
map has the shape the story asks for: `n ↦ (3^r · n + b) / 2^K` with
`b ≥ 0`.

### The exact integer relation

`BranchWord.closedForm : BranchWord.appliesTo word n →
2^K · trajectory n r = 3^r · n + b`, with `K` the valuation sum, `r`
the word's length, and `b` the offset.

This is a **multiplication equality over ℕ**, not a quotient. The story
is explicit that a truncated quotient must not be treated as if
divisibility were automatic, so the divisibility is stated and proved
separately:

`BranchWord.closedForm_divisible : 2^K ∣ 3^r · n + b`.

The witness is the word's own execution, and the divisibility is not
assumed anywhere: it follows from the exactness of the recorded
valuation at every step (`Nat.Prime.pow_dvd_iff_le_factorization` for
the inner step, `Nat.mul_div_cancel'` for the cancellation).

### The descent criterion

Two forms of the same criterion, one with a subtraction and one without.

- `BranchWord.descent_criterion`: if the word applies and the **integer**
  difference `(2^K - 3^r) · n > b` holds, then
  `trajectory n r < n`.
- `BranchWord.descent_criterion_nat`: the same conclusion from
  `3^r · n + b < 2^K · n`, which contains no subtraction at all.

The subtraction in the first form is an **integer** subtraction, so the
criterion stays meaningful when `2^K < 3^r`: in that case the hypothesis
simply cannot hold. The second form exists so that a consumer never has
to reason about a subtraction that could truncate. Neither form is a claim
about eventual descent: it certifies a *single* drop at a *single* depth.

## What the criterion is not

The criterion is a **finite** statement: it says that one recorded word
drops the orbit once. It does not say that some word exists for every
input, it does not say that the drop happens at a bounded depth, and it
does not say anything about convergence.

R05 proved that no fixed depth bounds the first descent of every positive
odd input. R06's criterion is compatible with that: it applies to a word
of whatever depth the evidence happens to record, and it places no bound
on that depth. A consumer that wants a universal statement still has to
face R05's obstruction.

## The trust boundary

**This story proves no convergence, no eventual descent, and no cycle
exclusion.**

The universal descent premise of R03 (`UniversalOddDescent`) remains
**OPEN**. This module does not assume it, refute it, or weaken it, and
every theorem here is unconditional *about finite words*: they quantify
over a word and an input, not over all inputs.

No `sorry`, no `admit`, no `axiom`, and no `native_decide`. The
two-adic valuation is never *evaluated* in the proofs: the inner
divisibility uses the Mathlib factorization lemmas symbolically, exactly
as R04 does.

The module's results are kernel-clean: they depend only on `propext`,
`Classical.choice`, and `Quot.sound`, and they are recorded as such in
`docs/theorem-axiom-manifest.json`.

## Reuse: the valuation lemma comes from R04

R06 needs exactly one fact about the two-adic valuation: that the
recorded exponent really is the valuation, so the divisor divides the
numerator exactly. R04 already proves the arithmetic-to-step bridge
(`twoAdicValuation_of_odd_factorization`, `acceleratedStep_of_odd_factorization`)
in `CollatzResearch.ArithmeticWitness`, so the *tests* in
`BranchWordSemanticsTests.lean` reuse R04's lemma instead of evaluating
a factorization. The arithmetic-to-step bridge is proved once, in R04.

## Files

| File | Role |
|---|---|
| `Lean/CollatzResearch/BranchWordSemantics.lean` | the bridge, the exact affine coefficients, the closed form, and the descent criteria |
| `Lean/CollatzResearch/BranchWordSemanticsTests.lean` | the empty-word boundary, the canonical `3 → 5 → 1` word, a one-step descent, and the boundaries the criterion must not overreach |

## The tests apply the theorems, they do not restate them

A test that proves a concrete equality with `decide` alone does not
exercise the generic statement, so every conclusion in the test module is
routed through an exported theorem:

- `word_one_four_execute_equals_trajectory` applies
  `BranchWord.execute_eq_trajectory` to the word `[1, 4]` at `3`;
- `word_one_four_closedForm` and `word_one_four_divisible` apply the
  closed form and its divisibility;
- `word_one_four_reaches_one` *derives* `trajectory 3 2 = 1` from the
  closed form instead of evaluating the orbit;
- `word_one_four_descent` and `word_one_four_descent_nat` apply both
  forms of the descent criterion;
- `emptyWord_execute_equals_trajectory`, `emptyWord_closedForm` and
  `emptyWord_affine_is_identity` cover the empty-word boundary.

The module also pins the boundaries the criterion must not overreach:
`word_two_not_appliesTo_five` (a word with the wrong recorded
valuation is rejected, not reinterpreted), `word_one_criterion_does_not_fire`
(the criterion is not vacuously true on an ascending word), and
`word_one_ascends` (that word really does ascend).
