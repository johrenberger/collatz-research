import CollatzResearch.AscentMacro

namespace CollatzResearch

-- Actual generic theorem application, including an arbitrary parameter.
example (u : Nat) (hu : 0 < u) :
    trajectory (macroStart 1 u) 0 = 2 * u - 1 := by
  simpa using macro_endpoint 1 u (by omega) hu

example (a u j : Nat) (hu : 0 < u) (hj : j + 1 < a) :
    twoAdicValuation (3 * trajectory (macroStart a u) j + 1) = 1 :=
  macro_prefix_valuation a u j hu hj

example (n : Nat) (hn : Odd n) :
    ∃ u, 0 < u ∧ Odd u ∧ n = macroStart (twoAdicValuation (n + 1)) u :=
  macro_representation_exact n hn

-- Boundary a=1 has an empty valuation-one prefix; its contracted step is separate.
example : trajectory (macroStart 1 1) 1 = 1 := by
  have h := acceleratedStep_of_odd_factorization 1 2 1 (by norm_num) (by decide)
  simpa [trajectory, macroStart] using h
example : twoAdicValuation (3 * trajectory (macroStart 1 1) 0 + 1) = 2 := by
  have h := twoAdicValuation_of_odd_factorization 1 2 1 (by norm_num) (by decide)
  simpa [trajectory, macroStart] using h

-- 7 -> 11 -> 17 -> 13: the complete three-step block does not descend.
example : trajectory (macroStart 3 1) 2 = 17 := by
  have h := macro_endpoint 3 1 (by decide) (by decide)
  norm_num [macroStart] at h ⊢
  exact h
theorem block_seven : trajectory (macroStart 3 1) 3 = 13 := by
  have hp := macro_endpoint 3 1 (by decide) (by decide)
  have he : trajectory (macroStart 3 1) 2 = 17 := by norm_num [macroStart] at hp ⊢; exact hp
  have hs := acceleratedStep_of_odd_factorization 17 2 13 (by norm_num) (by decide)
  change acceleratedStep (trajectory (macroStart 3 1) 2) = 13
  rw [he]; exact hs
example : ¬ trajectory (macroStart 3 1) 3 < macroStart 3 1 := by
  rw [block_seven]; norm_num [macroStart]; omega
example : 3 ^ 3 * 1 - 1 = 2 ^ 1 * 13 := by decide
example : ¬ (3 ^ 3 * 1 - 1 < 2 ^ 1 * (2 ^ 3 * 1 - 1)) := by decide

-- Descent of another block (5 -> 1) and strict inequality boundary.
example : trajectory (macroStart 1 3) 1 < macroStart 1 3 := by
  have hs := acceleratedStep_of_odd_factorization 5 4 1 (by norm_num) (by decide)
  simp [trajectory, macroStart, hs]
example : ¬ (3 ^ 1 * 1 - 1 < 2 ^ 1 * (2 ^ 1 * 1 - 1)) := by decide

-- Contracted output is odd and positive, and exact valuation is retained.
example (a u : Nat) (ha : 0 < a) (hu : 0 < u) (ho : Odd u) :
    ∃ b v, b = twoAdicValuation (3 ^ a * u - 1) ∧ 0 < b ∧ Odd v ∧ 0 < v ∧
      3 ^ a * u - 1 = 2 ^ b * v ∧
      twoAdicValuation (3 * trajectory (macroStart a u) (a - 1) + 1) = b + 1 ∧
      trajectory (macroStart a u) a = v :=
  macro_contracted_transition_exact a u ha hu ho

end CollatzResearch

namespace CollatzResearch
example (a u : Nat) (ha : 0 < a) (hu : 0 < u) (ho : Odd u)
    (h : 3 ^ a * u - 1 < 2 ^ twoAdicValuation (3 ^ a * u - 1) * (2 ^ a * u - 1)) :
    EventuallyDescends (macroStart a u) := macro_eventually_descends a u ha hu ho h
example : ¬ (0 < (0 : Nat)) := by decide

-- Exercise the composition theorem with a discharged concrete residual obligation.
example : EventuallyDescends (macroStart 1 3) := by
  have hv : twoAdicValuation (3 ^ 1 * 3 - 1) = 3 := by
    have h := valuation_pow_two_mul_odd 3 1 (by decide)
    norm_num at h ⊢
    exact h
  apply macro_eventually_descends 1 3 (by decide) (by decide) (by decide)
  rw [hv]
  norm_num
  omega
end CollatzResearch
