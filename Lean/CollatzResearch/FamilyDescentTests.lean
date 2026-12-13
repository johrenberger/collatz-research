import CollatzResearch.FamilyDescent

namespace CollatzResearch

private def oneModFour : ResidueFamily := ⟨4, 1, 5⟩

example : oneModFour.Contains 5 := by
  simp [ResidueFamily.Contains, oneModFour, Nat.odd_iff]

example : ¬ oneModFour.Contains 7 := by
  simp [ResidueFamily.Contains, oneModFour, Nat.odd_iff]

/-- Overlap does not supply a cover: 3 belongs to neither copy. -/
example : ¬ (∃ f ∈ [oneModFour, oneModFour], f.Contains 3) := by
  simp [ResidueFamily.Contains, oneModFour, Nat.odd_iff]

/-- A missing prefix member invalidates the completeness premise. -/
example : ¬ (∀ n, oneModFour.Contains n → n < 6 → n ∈ ([] : List Nat)) := by
  intro h
  have hm : oneModFour.Contains 5 := by
    simp [ResidueFamily.Contains, oneModFour, Nat.odd_iff]
  have := h 5 hm (by decide)
  simp at this

example (f : ResidueFamily) (e : FamilyDescentEvidence f) (n : Nat)
    (hn : f.Contains n) : EventuallyDescends n := e.sound n hn

private def oneModEight : ResidueFamily := ⟨8, 1, 5⟩

example : checkExactValuation oneModEight 2 = true := by decide
example : checkExactValuation oneModFour 2 = false := by decide
example : checkExactValuation ⟨8, 3, 5⟩ 2 = false := by decide
/-- Divisibility by four alone cannot establish valuation exactly two. -/
example : checkExactValuation ⟨8, 5, 5⟩ 2 = false := by decide
example : checkSingleStep oneModEight 2 = true := by decide
example (n : Nat) (hn : oneModEight.Contains n) : EventuallyDescends n :=
  checkSingleStep_sound oneModEight 2 (by decide) n hn
/-- At the non-strict endpoint the checker must reject. -/
example : checkAffineDescent ⟨8, 1, 1⟩ [2] = false := by decide
example : checkAffineDescent oneModEight [] = false := by decide

example : checkPrefix oneModFour 6 [(5, 1)] = true := by
  have hv : twoAdicValuation 16 = 4 := by
    have h := valuation_of_exact_remainder 5 4 (by decide)
    norm_num at h ⊢
    exact h
  have ht : trajectory 5 1 = 1 := by
    simp [trajectory, acceleratedStep, hv]
  simp [checkPrefix, checkException, acceleratedStep, hv, oneModFour, ResidueFamily.Contains, Nat.odd_iff]

example : checkPrefix oneModFour 6 [] = false := by decide
example : checkException (1, 1) = false := by
  have hv : twoAdicValuation 4 = 2 := by
    have h := valuation_of_exact_remainder 1 2 (by decide)
    norm_num at h ⊢
    exact h
  have ht : trajectory 1 1 = 1 := by simp [trajectory, acceleratedStep, hv]
  simp [checkException, acceleratedStep, hv]

example : checkException (5, 0) = false := by decide
example : ∀ B, ∃ n, B ≤ n ∧ oneModEight.Contains n :=
  oneModEight.unbounded (by decide) ⟨9, by decide⟩

/-- Nontrivial two-step certificate: 3 mod 64 → 5 mod 32 → 0 mod 1. -/
private def start64 : ResidueFamily := ⟨64, 3, 4⟩
private def middle32 : ResidueFamily := ⟨32, 5, 0⟩
private def last1 : ResidueFamily := ⟨1, 0, 0⟩

example : checkWord start64 [1, 4] [middle32, last1] = true := by decide
example (n : Nat) (hn : start64.Contains n) : EventuallyDescends n :=
  checkWord_sound start64 [1, 4] [middle32, last1] (by decide) n hn
example : checkPath start64 [1, 4] [middle32] = false := by decide
example : checkWord start64 [1, 4] [⟨32, 7, 0⟩, last1] = false := by decide
example : checkWord start64 [1, 4] [⟨16, 5, 0⟩, last1] = false := by decide
example : checkWord start64 [] [] = false := by decide

/-- Four steps exercise the recursive checker beyond the two-step fixture. -/
example : checkWord ⟨1024, 7, 7⟩ [1, 1, 2, 3]
    [⟨512, 11, 0⟩, ⟨256, 17, 0⟩, ⟨64, 13, 0⟩, ⟨8, 5, 0⟩] = true := by decide

/-- The empty interval must not enumerate the enormous lower prefix. -/
example : checkPrefix ⟨4, 1, 1000000000⟩ 1000000000 [] = true := by decide
example : checkPrefix ⟨4, 1, 1000000001⟩ 1000000000 [] = true := by decide
/-- Even in an empty interval all supplied witnesses must be checked. -/
example : checkPrefix ⟨4, 1, 1000000000⟩ 1000000000 [(5, 0)] = false := by decide
/-- Both the lower and upper included endpoints must be covered. -/
example : checkPrefix ⟨4, 1, 5⟩ 6 [] = false := by decide
example : checkPrefix ⟨4, 1, 9⟩ 10 [] = false := by decide
/-- Covering the lower endpoint does not hide a missing upper endpoint. -/
example : checkPrefix ⟨4, 1, 5⟩ 10 [(5, 1)] = false := by
  have hv : twoAdicValuation 16 = 4 := by
    have h := valuation_of_exact_remainder 5 4 (by decide)
    norm_num at h ⊢
    exact h
  simp [checkPrefix, checkException, acceleratedStep, hv, ResidueFamily.Contains, Nat.odd_iff]
  exact ⟨4, by decide, by decide, by decide, by decide⟩

end CollatzResearch
