import CollatzResearch.R12Obstruction

namespace CollatzResearch

example : r12Macro 27 = 31 := r12_macro_27
example : Odd 27 ∧ 1 < 27 := by decide
example : r12Rank 0 0 2 1 (r12Macro 27) = 63 := by
  rw [r12_macro_27]
  decide
example (c1 d1 c3 d3 : Nat) :
    ¬ ∀ n : Nat, Odd n → 1 < n →
      r12Rank c1 d1 c3 d3 (r12Macro n) < r12Rank c1 d1 c3 d3 n :=
  r12_universal_strict_decrease_obstruction c1 d1 c3 d3

end CollatzResearch
