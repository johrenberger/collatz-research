import CollatzResearch.ResidualEquivalence
namespace CollatzResearch
example : (List.range 256 |>.filter (fun n => decide (n % 2 = 1 ∧ n % 4 ≠ 1 ∧ n % 32 ≠ 19 ∧ n ≠ 3 ∧ n ≠ 7 ∧ n ≠ 11 ∧ n ≠ 43))).length = 52 := by decide
example : ¬ PostR09Residual 1 := by simp [PostR09Residual]
example : PostR09Residual 15 := by unfold PostR09Residual; decide
example : ¬ PostR09Residual 3 := by unfold PostR09Residual; decide
#print axioms universalOddDescent_of_singleton
end CollatzResearch
