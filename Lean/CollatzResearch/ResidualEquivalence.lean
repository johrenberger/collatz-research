import CollatzResearch.ResidueFamilySuite
import CollatzResearch.R09Replay

/-!
# STORY-005 — the standard converse and the residual-cover equivalence

Two equivalences between propositions, and no convergence claim.

`universalStandardConvergence_iff_universalOddDescent` says that
universal convergence on the positive domain of the standard map is
equivalent to `UniversalOddDescent`. `universalOddDescent_iff_residualDescent`
says that `UniversalOddDescent` is equivalent to eventual descent on the 52
odd residue classes modulo 256 that the post-R09 suite leaves open.

Neither side is proved here. Universal standard convergence and residual
descent are both still open, and these theorems say only that they stand
or fall together. The singleton application in `FamilyDescent` likewise
restates universal descent rather than discharging it, so no part of this
module reduces the open obligation.

**Trust discipline (ADR 0009).** Every result here rests on `propext`,
`Classical.choice`, and `Quot.sound` only. There are no admissions, and no
compiler-evaluated evidence on any proof path.
-/

namespace CollatzResearch

/-- Universal standard convergence is equivalent to universal odd descent.

The statement is an equivalence between two propositions, not a proof of
either: universal convergence on the positive domain of the standard map
stands or falls with `UniversalOddDescent`. -/
theorem universalStandardConvergence_iff_universalOddDescent :
    (∀ n, 0 < n → StandardReachesOne n) ↔ UniversalOddDescent := by
  constructor
  · intro h n ho hn
    obtain ⟨k, hk, hp, hl, _⟩ := eventually_descends_of_reaches_one ho hn
      (accelerated_reaches_one_of_standard n ho (h n (by omega)))
    exact ⟨k, hk, hp, hl⟩
  · exact universal_standard_convergence_of_universal_odd_descent

/-- The remaining odd inputs after the post-R09 checked families. -/
def PostR09Residual (n : Nat) : Prop :=
  Odd n ∧ 1 < n ∧ n % 4 ≠ 1 ∧ n % 32 ≠ 19 ∧
  n % 256 ≠ 3 ∧ n % 256 ≠ 7 ∧ n % 256 ≠ 11 ∧ n % 256 ≠ 43

def ResidualDescent : Prop := ∀ n, PostR09Residual n → EventuallyDescends n

theorem universalOddDescent_iff_residualDescent : UniversalOddDescent ↔ ResidualDescent := by
  constructor
  · intro h n hn
    exact h n hn.1 hn.2.1
  · intro h n ho hn
    by_cases h4 : n % 4 = 1
    · exact ⟨1, by decide, by
        have hh := Nat.odd_iff.mp (acceleratedStep_odd_of_odd n ho)
        simpa [trajectory] using (show 0 < acceleratedStep n by omega), by
        simpa [trajectory] using acceleratedStep_lt_of_mod_four n h4 hn⟩
    by_cases h32 : n % 32 = 19
    · exact outside_family_descends n ⟨by omega, ho, by change 1 ≤ n; omega, h32⟩
    by_cases h3 : n % 256 = 3
    · exact r09_residue_three_descends n ⟨by omega, ho, by change 1 ≤ n; omega, h3⟩
    by_cases h7 : n % 256 = 7
    · exact r09_residue_seven_descends n ⟨by omega, ho, by change 1 ≤ n; omega, h7⟩
    by_cases h11 : n % 256 = 11
    · exact r09_residue_eleven_descends n ⟨by omega, ho, by change 1 ≤ n; omega, h11⟩
    by_cases h43 : n % 256 = 43
    · exact r09_residue_forty_three_descends n ⟨by omega, ho, by change 1 ≤ n; omega, h43⟩
    exact h n ⟨ho, hn, h4, h32, h3, h7, h11, h43⟩

#print axioms universalStandardConvergence_iff_universalOddDescent
#print axioms universalOddDescent_iff_residualDescent
end CollatzResearch
