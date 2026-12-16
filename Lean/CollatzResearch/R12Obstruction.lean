import CollatzResearch.AscentMacro

/-! R12: an obstruction to universal one-macro strict decrease, not convergence. -/
namespace CollatzResearch

/-- The R11 two-state affine rank, generalized to arbitrary natural coefficients. -/
def r12Rank (c1 d1 c3 d3 n : Nat) : Nat :=
  if n % 4 = 1 then c1 * n + d1 else c3 * n + d3

/-- The R10 macro length is the exact valuation of the start plus one. -/
def r12Macro (n : Nat) : Nat := trajectory n (twoAdicValuation (n + 1))

/-- The concrete witness is an actual R10 macro transition. -/
theorem r12_macro_27 : r12Macro 27 = 31 := by
  have hv : twoAdicValuation (27 + 1) = 2 := by
    have h := valuation_pow_two_mul_odd 2 7 (by decide)
    norm_num at h ⊢
    exact h
  have hp := macro_endpoint 2 7 (by decide) (by decide)
  have he : trajectory 27 1 = 41 := by
    norm_num [macroStart] at hp ⊢
    exact hp
  have hs := acceleratedStep_of_odd_factorization 41 2 31 (by norm_num) (by decide)
  unfold r12Macro
  rw [hv]
  change acceleratedStep (trajectory 27 1) = 31
  rw [he]
  exact hs

/-- Every natural-coefficient R11-state affine rank fails at one domain member. -/
theorem r12_universal_strict_decrease_obstruction (c1 d1 c3 d3 : Nat) :
    ¬ ∀ n : Nat, Odd n → 1 < n →
      r12Rank c1 d1 c3 d3 (r12Macro n) < r12Rank c1 d1 c3 d3 n := by
  intro h
  have hw := h 27 (by decide) (by decide)
  rw [r12_macro_27] at hw
  simp [r12Rank] at hw
  omega

end CollatzResearch
