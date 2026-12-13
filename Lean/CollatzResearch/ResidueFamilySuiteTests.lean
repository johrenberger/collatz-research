import CollatzResearch.ResidueFamilySuite

namespace CollatzResearch

example : acceleratedStep 1 = 1 := acceleratedStep_one_r08
example : ¬ EventuallyDescends 1 := one_not_eventually_descends
example : acceleratedStep 5 < 5 := acceleratedStep_lt_of_mod_four 5 (by decide) (by decide)
example : twoAdicValuation (3 * 5 + 1) ≥ 3 :=
  valuation_at_least_three_of_five_mod_eight 5 (by decide)
example (n : Nat) (hn : outsideFamily.Contains n) : EventuallyDescends n :=
  outside_family_descends n hn
example : 19 % 4 ≠ 1 := by decide
example : 19 % 32 ∉ residualResidues := by decide
example : 3 % 32 ∈ residualResidues := by decide
example (n : Nat) (ho : Odd n) (hn : 1 < n) (hr : n % 32 ∈ residualResidues) :
    n % 4 ≠ 1 ∧ ¬ outsideFamily.Contains n := (residual_exact n ho hn).mpr hr

end CollatzResearch
