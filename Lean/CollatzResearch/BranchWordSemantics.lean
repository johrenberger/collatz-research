import CollatzResearch.Affine
import CollatzResearch.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch-word trajectory semantics and affine descent criteria (story R06)

Story R06 asks for the *finite* semantics of a branch word: what a word
means when it is applied to a positive odd input, how the induced affine
map relates to the accelerated trajectory, and under which explicit
divisibility condition the word produces a strict descent.

## What this module proves

1. `BranchWord.execute_eq_trajectory`: under `BranchWord.appliesTo`, the
   word executor and the accelerated trajectory agree. This is the bridge
   between the *symbolic* branch-word semantics (R04/R05) and the
   *dynamic* accelerated map of `CollatzResearch.Basic`.
2. `BranchWord.toAffine_a`, `BranchWord.toAffine_k`, `BranchWord.toAffine_b`:
   the affine map induced by a word has coefficient `3 ^ word.length`,
   denominator exponent the valuation sum, and a nonnegative offset.
3. `BranchWord.closedForm`: the exact identity
   `2 ^ K * trajectory n r = 3 ^ r * n + b`, together with the *explicit*
   divisibility `2 ^ K | 3 ^ r * n + b` (`BranchWord.closedForm_divisible`).
   No truncated quotient is assumed anywhere: the identity is a
   multiplication equality over `ℕ`.
4. `BranchWord.descent_criterion`: with the **integer** difference
   `(2 ^ K - 3 ^ r) * n > b`, the trajectory value at depth `r` is
   strictly below the input. `BranchWord.descent_criterion_nat` states the
   same criterion with no subtraction at all.

## What this module does not prove

This module proves **no convergence, no eventual descent, and no cycle
exclusion**. It characterises a *finite* word and the criterion under
which that word descends once. The universal descent premise of R03
(`UniversalOddDescent`) remains **OPEN**; this module neither assumes nor
refutes it. R05's negative result (no fixed depth bounds the first
descent) is unaffected and remains valid.

No `sorry`, no `admit`, no `axiom`, and no `native_decide`.
-/

namespace CollatzResearch

/-! ## Aggregates of a branch word -/

/-- The total two-adic exponent consumed by a branch word: the sum of the
positive valuations the word records.

The order of the sum follows the composition order of `AffineMap.comp`,
so that the denominator exponent of `BranchWord.toAffine` is this sum
by construction. -/
def BranchWord.valuationSum : BranchWord → Nat
  | [] => 0
  | k :: rest => BranchWord.valuationSum rest + (k : Nat)

/-- The additive offset accumulated by a branch word.

This is the constant term of the affine map induced by the word: it is
the part of the numerator that does not come from the input. -/
def BranchWord.offset : BranchWord → Nat
  | [] => 0
  | k :: rest => 3 ^ rest.length + BranchWord.offset rest * 2 ^ (k : Nat)

/-- A trajectory that starts one accelerated step later agrees with the
original trajectory shifted by one step.

This is the reindexing that lets a branch word be read as a prefix of an
accelerated trajectory: the word's first step and the trajectory's first
step are the same operation. -/
theorem trajectory_acceleratedStep_shift (n j : Nat) :
    trajectory (acceleratedStep n) j = acceleratedStep (trajectory n j) := by
  induction j with
  | zero =>
      simp [trajectory_zero]
  | succ j ih =>
      have hlhs : trajectory (acceleratedStep n) (j + 1)
          = acceleratedStep (trajectory (acceleratedStep n) j) :=
        trajectory_succ _ _
      have hrhs : acceleratedStep (trajectory n (j + 1))
          = acceleratedStep (acceleratedStep (trajectory n j)) := by
        rw [trajectory_succ]
      rw [hlhs, ih, hrhs]

/-! ## The word executor and the accelerated trajectory agree -/

/-- **Executing a branch word equals the accelerated trajectory of the same
length.**

Under `BranchWord.appliesTo` the word records the exact two-adic
valuation of every step, so the word executor and the accelerated map
perform the same sequence of operations.

The intermediate values stay positive and odd because `appliesTo` records
the exact valuation at every step: the divisor `2 ^ k` is the *whole*
two-adic part of `3 * n + 1`, so the quotient is the odd part and the
word's own hypothesis supplies the oddness of the next state. -/
theorem BranchWord.execute_eq_trajectory (word : BranchWord) (n : Nat)
    (h : BranchWord.appliesTo word n) :
    BranchWord.execute word n = trajectory n word.length := by
  induction word generalizing n with
  | nil =>
      simp [BranchWord.execute, trajectory_zero]
  | cons k rest ih =>
      have htv : twoAdicValuation (3 * n + 1) = (k : Nat) := h.2.2.1
      have hrest : BranchWord.appliesTo rest (Nat.div (3 * n + 1) (2 ^ (k : Nat))) := h.2.2.2
      -- The recorded valuation is the two-adic valuation, so the word's
      -- step is the accelerated step.
      have hstep : acceleratedStep n = Nat.div (3 * n + 1) (2 ^ (k : Nat)) := by
        have h : acceleratedStep n = (3 * n + 1) / 2 ^ (k : Nat) := by
          unfold acceleratedStep
          rw [htv]
        exact h
      have hrest' : BranchWord.appliesTo rest (acceleratedStep n) := by
        rw [hstep]
        exact hrest
      have ih' := ih _ hrest'
      -- The word's own step is the trajectory's first step, and the
      -- induction hypothesis covers the rest of the word.
      have hexec : BranchWord.execute rest (Nat.div (3 * n + 1) (2 ^ (k : Nat)))
          = trajectory n (rest.length + 1) := by
        rw [hstep.symm, ih', trajectory_acceleratedStep_shift, trajectory_succ]
      simp only [BranchWord.execute, List.length_cons]
      exact hexec

/-! ## The affine map induced by a branch word -/

/-- **The affine coefficient of a branch word is `3 ^ word.length`.**

Each recorded step contributes one factor of three to the numerator. -/
theorem BranchWord.toAffine_a (word : BranchWord) :
    (BranchWord.toAffine word).a = ((3 ^ word.length : Nat) : Int) := by
  induction word with
  | nil =>
      simp [BranchWord.toAffine, AffineMap.id]
  | cons k rest ih =>
      have ha : (BranchWord.toAffine (k :: rest)).a
          = (BranchWord.toAffine rest).a * 3 := by
        simp [BranchWord.toAffine, AffineMap.comp, AffineMap.step]
      rw [ha, ih]
      rw [List.length_cons, Nat.pow_succ]
      exact (Int.natCast_mul (3 ^ List.length rest) 3).symm

/-- **The denominator exponent of a branch word is its valuation sum.** -/
theorem BranchWord.toAffine_k (word : BranchWord) :
    (BranchWord.toAffine word).k = BranchWord.valuationSum word := by
  induction word with
  | nil =>
      rfl
  | cons k rest ih =>
      have hk : (BranchWord.toAffine (k :: rest)).k
          = (BranchWord.toAffine rest).k + (k : Nat) := by
        simp [BranchWord.toAffine, AffineMap.comp, AffineMap.step]
      rw [hk, ih]
      rfl

/-- **The affine offset of a branch word is `BranchWord.offset`.** -/
theorem BranchWord.toAffine_b (word : BranchWord) :
    (BranchWord.toAffine word).b = (BranchWord.offset word : Int) := by
  induction word with
  | nil =>
      simp [BranchWord.toAffine, AffineMap.id, BranchWord.offset]
  | cons k rest ih =>
      have hb : (BranchWord.toAffine (k :: rest)).b
          = (BranchWord.toAffine rest).a * 1
            + (BranchWord.toAffine rest).b * ((2 ^ (k : Nat) : Nat) : Int) := by
        simp [BranchWord.toAffine, AffineMap.comp, AffineMap.step]
      rw [hb, BranchWord.toAffine_a rest, ih]
      simp only [BranchWord.offset]
      rw [Int.mul_one]
      rw [← Int.natCast_mul (BranchWord.offset rest) (2 ^ (k : Nat))]
      rw [← Int.natCast_add (3 ^ List.length rest) (BranchWord.offset rest * 2 ^ (k : Nat))]

/-- **The affine offset of a branch word is nonnegative.** -/
theorem BranchWord.toAffine_b_nonneg (word : BranchWord) :
    0 ≤ (BranchWord.toAffine word).b := by
  rw [BranchWord.toAffine_b]
  exact (Int.ofNat_le (m := 0) (n := BranchWord.offset word)).mpr (Nat.zero_le _)

/-! ## The closed form -/

/-- **The closed form of a branch word, over `ℕ`.**

Under `appliesTo` the word is exact at every step, so the numerator
divides the denominator without remainder. This is a multiplication
equality, not a quotient: no truncated division is used. -/
theorem BranchWord.closedForm_execute (word : BranchWord) (n : Nat)
    (h : BranchWord.appliesTo word n) :
    2 ^ BranchWord.valuationSum word * BranchWord.execute word n
      = 3 ^ word.length * n + BranchWord.offset word := by
  induction word generalizing n with
  | nil =>
      simp [BranchWord.execute, BranchWord.valuationSum, BranchWord.offset]
  | cons k rest ih =>
      have htv : twoAdicValuation (3 * n + 1) = (k : Nat) := h.2.2.1
      have hrest : BranchWord.appliesTo rest (Nat.div (3 * n + 1) (2 ^ (k : Nat))) := h.2.2.2
      -- The recorded valuation is the two-adic valuation, so the divisor
      -- really does divide the numerator.
      have hdvd : 2 ^ (k : Nat) ∣ (3 * n + 1) := by
        rw [Nat.Prime.pow_dvd_iff_le_factorization (p := 2) (k := (k : Nat))
          (n := 3 * n + 1) Nat.prime_two (by omega)]
        rw [← htv]
        unfold twoAdicValuation
        exact le_rfl
      have hexact : 2 ^ (k : Nat) * Nat.div (3 * n + 1) (2 ^ (k : Nat)) = 3 * n + 1 :=
        Nat.mul_div_cancel' hdvd
      have ih' := ih _ hrest
      rw [BranchWord.execute, BranchWord.valuationSum, BranchWord.offset,
        List.length_cons, Nat.pow_add, Nat.pow_add]
      calc
        2 ^ BranchWord.valuationSum rest * 2 ^ (k : Nat)
              * BranchWord.execute rest (Nat.div (3 * n + 1) (2 ^ (k : Nat)))
            = 2 ^ (k : Nat)
                * (2 ^ BranchWord.valuationSum rest
                  * BranchWord.execute rest (Nat.div (3 * n + 1) (2 ^ (k : Nat)))) := by ring
        _ = 2 ^ (k : Nat)
                * (3 ^ rest.length * Nat.div (3 * n + 1) (2 ^ (k : Nat))
                  + BranchWord.offset rest) := by rw [ih']
        _ = 3 ^ rest.length * (2 ^ (k : Nat) * Nat.div (3 * n + 1) (2 ^ (k : Nat)))
              + 2 ^ (k : Nat) * BranchWord.offset rest := by ring
        _ = 3 ^ rest.length * (3 * n + 1)
              + 2 ^ (k : Nat) * BranchWord.offset rest := by rw [hexact]
        _ = 3 ^ rest.length * 3 * n
              + (3 ^ rest.length + BranchWord.offset rest * 2 ^ (k : Nat)) := by ring

/-- **The closed form of a branch word, stated on the accelerated
trajectory.**

This is the R06 headline identity: the trajectory of depth `r` along the
word is exactly `(3 ^ r * n + b) / 2 ^ K`, with the division exact. -/
theorem BranchWord.closedForm (word : BranchWord) (n : Nat)
    (h : BranchWord.appliesTo word n) :
    2 ^ BranchWord.valuationSum word * trajectory n word.length
      = 3 ^ word.length * n + BranchWord.offset word := by
  rw [← BranchWord.execute_eq_trajectory word n h]
  exact BranchWord.closedForm_execute word n h

/-- **The numerator of the closed form is divisible by the denominator.**

This is the *explicit* divisibility that the closed form rests on: the
quotient `(3 ^ r * n + b) / 2 ^ K` is exact, so no truncated division
is involved. -/
theorem BranchWord.closedForm_divisible (word : BranchWord) (n : Nat)
    (h : BranchWord.appliesTo word n) :
    2 ^ BranchWord.valuationSum word ∣ 3 ^ word.length * n + BranchWord.offset word := by
  refine ⟨BranchWord.execute word n, ?_⟩
  exact (BranchWord.closedForm_execute word n h).symm

/-! ## The descent criterion -/

/-- **The affine descent criterion for a branch word.**

Suppose the word applies to `n`, and the **integer** difference between
the denominator exponent and the numerator coefficient, multiplied by
`n`, exceeds the offset:
`(2 ^ K - 3 ^ r) * n > b`.

Then the trajectory value at depth `r` is strictly below the input.

The subtraction is an integer subtraction, so the criterion stays
meaningful when `2 ^ K` is below `3 ^ r` (in which case it simply
cannot hold). -/
theorem BranchWord.descent_criterion (word : BranchWord) (n : Nat)
    (h : BranchWord.appliesTo word n)
    (hgt : (((2 ^ BranchWord.valuationSum word : Nat) : Int)
              - ((3 ^ word.length : Nat) : Int)) * (n : Int)
            > (BranchWord.offset word : Int)) :
    trajectory n word.length < n := by
  have hcf : 2 ^ BranchWord.valuationSum word * trajectory n word.length
      = 3 ^ word.length * n + BranchWord.offset word :=
    BranchWord.closedForm word n h
  -- The integer criterion is exactly the natural one, read in Z.
  have hint : ((3 ^ word.length : Nat) : Int) * (n : Int)
        + (BranchWord.offset word : Int)
      < ((2 ^ BranchWord.valuationSum word : Nat) : Int) * (n : Int) := by
    linarith
  have hnat : 3 ^ word.length * n + BranchWord.offset word
      < 2 ^ BranchWord.valuationSum word * n :=
    Int.ofNat_lt.mp hint
  have hmul : 2 ^ BranchWord.valuationSum word * trajectory n word.length
      < 2 ^ BranchWord.valuationSum word * n := by
    rw [hcf]
    exact hnat
  exact (Nat.mul_lt_mul_left (Nat.pow_pos (by norm_num))).mp hmul

/-- **The affine descent criterion without any subtraction.**

This is the same criterion as `BranchWord.descent_criterion`, stated so
that no subtraction appears anywhere: the numerator of the closed form
is strictly below the denominator times the input. -/
theorem BranchWord.descent_criterion_nat (word : BranchWord) (n : Nat)
    (h : BranchWord.appliesTo word n)
    (hlt : 3 ^ word.length * n + BranchWord.offset word
        < 2 ^ BranchWord.valuationSum word * n) :
    trajectory n word.length < n := by
  have hcf : 2 ^ BranchWord.valuationSum word * trajectory n word.length
      = 3 ^ word.length * n + BranchWord.offset word :=
    BranchWord.closedForm word n h
  have hmul : 2 ^ BranchWord.valuationSum word * trajectory n word.length
      < 2 ^ BranchWord.valuationSum word * n := by
    rw [hcf]
    exact hlt
  exact (Nat.mul_lt_mul_left (Nat.pow_pos (by norm_num))).mp hmul

end CollatzResearch
