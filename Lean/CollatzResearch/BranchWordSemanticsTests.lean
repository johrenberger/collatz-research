import CollatzResearch.ArithmeticWitness
import CollatzResearch.BranchWordSemantics

/-!
# Regression tests for the branch-word trajectory semantics (story R06)

These tests apply the exported generic theorems of
`CollatzResearch.BranchWordSemantics` to concrete branch words. A test
that proves a concrete equality with `decide` alone does not exercise the
generic statement, so every conclusion below is routed through the
exported theorem; `decide` and `norm_num` appear only in the
*hypotheses* (does this word apply here?) and in pure arithmetic.

The two-adic valuation is never evaluated. The hypotheses that a word
applies are discharged with R04's symbolic arithmetic-to-step bridge
(`twoAdicValuation_of_odd_factorization`), so the proofs never compute a
factorization.

No test uses `native_decide`: every concrete value is either obtained by
applying a generic theorem or by evaluating pure arithmetic in the Lean
kernel.

No test asserts a convergence claim. A bound that is hit is an unknown
outcome, never a negative universal conclusion.
-/


namespace CollatzResearch

/-! ## Helpers -/

/-- Cancel a positive common factor on the *left* of an equality.

`Nat.mul_right_cancel` cancels the right-hand factor, so the common
factor is moved with `Nat.mul_comm` first. -/
private theorem mul_cancel_left {m n k : Nat} (hm : 0 < m) (h : m * n = m * k) :
    n = k := by
  rw [Nat.mul_comm m n, Nat.mul_comm m k] at h
  exact Nat.mul_right_cancel hm h

/-! ## The two-adic valuations of the canonical trajectory -/

/-- **The first step of the trajectory from `3` has valuation one.**

Proved from R04's arithmetic-to-step bridge, so the valuation is never
*evaluated*: `3 * 3 + 1 = 2 ^ 1 * 5` and `5` is odd. -/
theorem valuation_three_first_step : twoAdicValuation (3 * 3 + 1) = 1 :=
  twoAdicValuation_of_odd_factorization 3 1 5 (by norm_num) (by decide)

/-- **The second step of the trajectory from `3` has valuation four.**

`3 * 5 + 1 = 2 ^ 4 * 1` and `1` is odd. -/
theorem valuation_three_second_step : twoAdicValuation (3 * 5 + 1) = 4 :=
  twoAdicValuation_of_odd_factorization 5 4 1 (by norm_num) (by decide)

/-- **The first accelerated step divides `3 * 3 + 1` by two.** -/
theorem div_three_first : Nat.div (3 * 3 + 1) (2 ^ ((1 : ℕ+) : Nat)) = 5 := by
  norm_num

/-- **The second accelerated step divides `3 * 5 + 1` by sixteen.** -/
theorem div_three_second : Nat.div (3 * 5 + 1) (2 ^ ((4 : ℕ+) : Nat)) = 1 := by
  norm_num

/-! ## The affine data of the words used below -/

/-- The word `[1]` consumes one power of two. -/
theorem word_one_valuationSum : BranchWord.valuationSum [1] = 1 := by rfl

/-- The word `[1]` has offset one. -/
theorem word_one_offset : BranchWord.offset [1] = 1 := by rfl

/-- The word `[4]` consumes four powers of two. -/
theorem word_four_valuationSum : BranchWord.valuationSum [4] = 4 := by rfl

/-- The word `[4]` has offset one. -/
theorem word_four_offset : BranchWord.offset [4] = 1 := by rfl

/-- The word `[1, 4]` consumes five powers of two. -/
theorem word_one_four_valuationSum : BranchWord.valuationSum [1, 4] = 5 := by rfl

/-- The word `[1, 4]` has offset five. -/
theorem word_one_four_offset : BranchWord.offset [1, 4] = 5 := by rfl

/-! ## The empty-word boundary -/

/-- The empty word applies to the input `1`. -/
theorem emptyWord_appliesTo_one : BranchWord.appliesTo [] 1 :=
  ⟨by omega, by omega⟩

/-- **The empty word's executor agrees with the trajectory.**

The conclusion comes from the exported generic theorem, not from a
restatement of it. -/
theorem emptyWord_execute_equals_trajectory :
    BranchWord.execute [] 1 = trajectory 1 0 :=
  BranchWord.execute_eq_trajectory [] 1 emptyWord_appliesTo_one

/-- **The empty word's closed form is the identity.** -/
theorem emptyWord_closedForm :
    2 ^ BranchWord.valuationSum ([] : BranchWord) * trajectory 1 0
      = 3 ^ 0 * 1 + BranchWord.offset ([] : BranchWord) :=
  BranchWord.closedForm [] 1 emptyWord_appliesTo_one

/-- **The empty word induces the identity affine map.** -/
theorem emptyWord_affine_is_identity :
    (BranchWord.toAffine ([] : BranchWord)).a = 1
      ∧ (BranchWord.toAffine ([] : BranchWord)).k = 0
      ∧ (BranchWord.toAffine ([] : BranchWord)).b = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BranchWord.toAffine_a]
    norm_num
  · rw [BranchWord.toAffine_k]
    rfl
  · rw [BranchWord.toAffine_b]
    rfl

/-- **The descent criterion cannot fire for the empty word.**

A zero-step word cannot descend: the criterion's hypothesis is false, so
the criterion is vacuous at the empty word rather than unsound. -/
theorem emptyWord_criterion_vacuous :
    ¬ (((2 ^ BranchWord.valuationSum ([] : BranchWord) : Nat) : Int)
        - ((3 ^ ([] : BranchWord).length : Nat) : Int)) * (1 : Int)
        > (BranchWord.offset ([] : BranchWord) : Int) := by
  simp [BranchWord.valuationSum, BranchWord.offset]

/-! ## A nonempty word: the canonical 3 → 5 → 1 trajectory -/

/-- **The word `[1, 4]` applies to `3`.**

The word records the exact valuation of each step: one for `3` and four
for `5`. -/
theorem word_one_four_appliesTo_three : BranchWord.appliesTo [1, 4] 3 := by
  refine ⟨by omega, by omega, valuation_three_first_step, ?_⟩
  rw [div_three_first]
  refine ⟨by omega, by omega, valuation_three_second_step, ?_⟩
  rw [div_three_second]
  exact ⟨by omega, by omega⟩

/-- **The word's executor agrees with the accelerated trajectory.** -/
theorem word_one_four_execute_equals_trajectory :
    BranchWord.execute [1, 4] 3 = trajectory 3 2 :=
  BranchWord.execute_eq_trajectory [1, 4] 3 word_one_four_appliesTo_three

/-- **The closed form relates the trajectory to the affine data.** -/
theorem word_one_four_closedForm :
    2 ^ BranchWord.valuationSum [1, 4] * trajectory 3 2
      = 3 ^ 2 * 3 + BranchWord.offset [1, 4] :=
  BranchWord.closedForm [1, 4] 3 word_one_four_appliesTo_three

/-- **The closed form's numerator is divisible by its denominator.**

This is the explicit divisibility behind the closed form: the quotient is
exact, so no truncated division is involved. -/
theorem word_one_four_divisible :
    2 ^ BranchWord.valuationSum [1, 4] ∣ 3 ^ 2 * 3 + BranchWord.offset [1, 4] :=
  BranchWord.closedForm_divisible [1, 4] 3 word_one_four_appliesTo_three

/-- **The closed form forces the trajectory to reach one.**

The value is *derived* from the generic closed form, not read off an
evaluated orbit: the closed form says `2 ^ 5 * trajectory 3 2 = 3 ^ 2 * 3 + 5`,
and the arithmetic then gives `trajectory 3 2 = 1`. -/
theorem word_one_four_reaches_one : trajectory 3 2 = 1 := by
  have h := BranchWord.closedForm [1, 4] 3 word_one_four_appliesTo_three
  rw [word_one_four_valuationSum, word_one_four_offset] at h
  have h2 : (2 ^ 5 : Nat) * trajectory 3 2 = 2 ^ 5 * 1 := by
    calc (2 ^ 5 : Nat) * trajectory 3 2 = 3 ^ 2 * 3 + 5 := h
      _ = 2 ^ 5 * 1 := by norm_num
  exact mul_cancel_left (by norm_num) h2

/-- **The descent criterion fires for the word `[1, 4]` at `3`.**

The integer criterion `(2 ^ 5 - 3 ^ 2) * 3 > 5` holds, so the trajectory
drops below its input after two accelerated steps. -/
theorem word_one_four_descent : trajectory 3 2 < 3 := by
  apply BranchWord.descent_criterion [1, 4] 3 word_one_four_appliesTo_three
  norm_num [BranchWord.valuationSum, BranchWord.offset]

/-- **The subtraction-free descent criterion fires for the same word.** -/
theorem word_one_four_descent_nat : trajectory 3 2 < 3 := by
  apply BranchWord.descent_criterion_nat [1, 4] 3 word_one_four_appliesTo_three
  norm_num [BranchWord.valuationSum, BranchWord.offset]

/-! ## A one-step descent -/

/-- **The word `[4]` applies to `5`.** -/
theorem word_four_appliesTo_five : BranchWord.appliesTo [4] 5 := by
  refine ⟨by omega, by omega, valuation_three_second_step, ?_⟩
  rw [div_three_second]
  exact ⟨by omega, by omega⟩

/-- **The one-step descent from `5` to `1` is certified by the criterion.** -/
theorem word_four_descent : trajectory 5 1 < 5 := by
  apply BranchWord.descent_criterion [4] 5 word_four_appliesTo_five
  norm_num [BranchWord.valuationSum, BranchWord.offset]

/-- **The closed form gives the one-step value.** -/
theorem word_four_value : trajectory 5 1 = 1 := by
  have h := BranchWord.closedForm [4] 5 word_four_appliesTo_five
  rw [word_four_valuationSum, word_four_offset] at h
  have h2 : (2 ^ 4 : Nat) * trajectory 5 1 = 2 ^ 4 * 1 := by
    calc (2 ^ 4 : Nat) * trajectory 5 1 = 3 ^ 1 * 5 + 1 := h
      _ = 2 ^ 4 * 1 := by norm_num
  exact mul_cancel_left (by norm_num) h2

/-! ## Boundaries the criterion must not overreach -/

/-- **A word whose recorded valuation is wrong does not apply.**

`[2]` claims the step out of `5` has valuation two, but `3 * 5 + 1`
has valuation four. The word is rejected rather than reinterpreted. -/
theorem word_two_not_appliesTo_five : ¬ BranchWord.appliesTo [2] 5 := by
  intro h
  have hval : twoAdicValuation (3 * 5 + 1) = 2 := h.2.2.1
  have hfour : twoAdicValuation (3 * 5 + 1) = 4 := valuation_three_second_step
  omega

/-- **The word `[1]` applies to `3`.** -/
theorem word_one_appliesTo_three : BranchWord.appliesTo [1] 3 := by
  refine ⟨by omega, by omega, valuation_three_first_step, ?_⟩
  rw [div_three_first]
  exact ⟨by omega, by omega⟩

/-- **The descent criterion does not fire on an ascending word.**

The word `[1]` sends `3` up to `5`, and the integer criterion
`(2 ^ 1 - 3 ^ 1) * 3 > 1` is false. The criterion is not vacuously
true. -/
theorem word_one_criterion_does_not_fire :
    ¬ (((2 ^ BranchWord.valuationSum [1] : Nat) : Int)
        - ((3 ^ 1 : Nat) : Int)) * (3 : Int)
        > (BranchWord.offset [1] : Int) := by
  norm_num [BranchWord.valuationSum, BranchWord.offset]

/-- **The ascending word really does ascend.** -/
theorem word_one_ascends : trajectory 3 1 = 5 := by
  have h := BranchWord.closedForm [1] 3 word_one_appliesTo_three
  rw [word_one_valuationSum, word_one_offset] at h
  have h2 : (2 ^ 1 : Nat) * trajectory 3 1 = 2 ^ 1 * 5 := by
    calc (2 ^ 1 : Nat) * trajectory 3 1 = 3 ^ 1 * 3 + 1 := h
      _ = 2 ^ 1 * 5 := by norm_num
  exact mul_cancel_left (by norm_num) h2

end CollatzResearch
