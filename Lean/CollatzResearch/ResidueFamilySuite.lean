import CollatzResearch.FamilyDescent

/-! Baseline residue families for R08, not a global convergence proof. -/
namespace CollatzResearch

/-- The residue gives a valuation lower bound, not an exact branch word. -/
theorem valuation_at_least_two_of_mod_four (n : Nat) (hmod : n % 4 = 1) :
    2 ≤ twoAdicValuation (3 * n + 1) := by
  have hdiv : 2 ^ 2 ∣ 3 * n + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have h : (3 * n + 1) % 4 = 0 := by omega
    simpa using h
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdiv

/-- Every input greater than one that is 1 modulo 4 strictly descends in
one accelerated step. The excluded input 1 is a fixed point. -/
theorem acceleratedStep_lt_of_mod_four (n : Nat) (hmod : n % 4 = 1)
    (hn : 1 < n) : acceleratedStep n < n := by
  have hk := valuation_at_least_two_of_mod_four n hmod
  have hden : 4 ≤ 2 ^ twoAdicValuation (3 * n + 1) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hbound : (3 * n + 1) / 2 ^ twoAdicValuation (3 * n + 1) ≤
      (3 * n + 1) / 4 := Nat.div_le_div_left hden (by decide)
  have hlt : (3 * n + 1) / 4 < n := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr
    omega
  exact lt_of_le_of_lt hbound hlt

/-- The excluded input 1 is a fixed point, so it cannot strictly descend. -/
theorem acceleratedStep_one_r08 : acceleratedStep 1 = 1 := by
  have hv : twoAdicValuation 4 = 2 := by
    have h := valuation_of_exact_remainder 1 2 (by decide)
    norm_num at h ⊢
    exact h
  simp [acceleratedStep, hv]

theorem one_not_eventually_descends : ¬ EventuallyDescends 1 := by
  have htraj : ∀ k, trajectory 1 k = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [trajectory, ih, acceleratedStep_one_r08]
  rintro ⟨k, _, _, hlt⟩
  rw [htraj k] at hlt
  omega

/-- The mod-4 lower bound does not fix a word: the subclass 1 mod 8 has
exact valuation two, while 5 mod 8 has valuation at least three. -/
theorem exact_two_of_one_mod_eight (n : Nat)
    (hn : (⟨8, 1, 1⟩ : ResidueFamily).Contains n) :
    twoAdicValuation (3 * n + 1) = 2 :=
  checkExactValuation_sound ⟨8, 1, 1⟩ 2 n (by decide) hn

theorem valuation_at_least_three_of_five_mod_eight (n : Nat)
    (hmod : n % 8 = 5) : 3 ≤ twoAdicValuation (3 * n + 1) := by
  have hdiv : 2 ^ 3 ∣ 3 * n + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have h : (3 * n + 1) % 8 = 0 := by omega
    simpa using h
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdiv

theorem mandatory_family_unbounded :
    ∀ B, ∃ n, B ≤ n ∧ (⟨4, 1, 5⟩ : ResidueFamily).Contains n :=
  (⟨4, 1, 5⟩ : ResidueFamily).unbounded (by decide) ⟨5, by decide⟩

/-- Search-selected outside class: 19 mod 32, word [1,3], lower bound 1,
with no exceptional prefix. -/
def outsideFamily : ResidueFamily := ⟨32, 19, 1⟩
def outsideChain : List ResidueFamily := [⟨16, 13, 0⟩, ⟨2, 1, 0⟩]

theorem outside_family_descends (n : Nat) (hn : outsideFamily.Contains n) :
    EventuallyDescends n :=
  checkWord_sound outsideFamily [1, 3] outsideChain (by decide) n hn

theorem outside_family_unbounded :
    ∀ B, ∃ n, B ≤ n ∧ outsideFamily.Contains n :=
  outsideFamily.unbounded (by decide) ⟨19, by decide⟩

theorem outside_empty_prefix : checkPrefix outsideFamily 1 [] = true := by decide

def residualResidues : List Nat := [3, 7, 11, 15, 23, 27, 31]

/-- Exact complement on the odd domain above one, at common modulus 32. -/
theorem residual_exact (n : Nat) (hodd : Odd n) (hn : 1 < n) :
    (n % 4 ≠ 1 ∧ ¬ outsideFamily.Contains n) ↔ n % 32 ∈ residualResidues := by
  have hm4 : n % 32 % 4 = n % 4 := Nat.mod_mod_of_dvd n (by decide : 4 ∣ 32)
  have hm2 : n % 32 % 2 = n % 2 := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 32)
  have ho := Nat.odd_iff.mp hodd
  have hb := Nat.mod_lt n (by decide : 0 < 32)
  simp only [outsideFamily, ResidueFamily.Contains, residualResidues, List.mem_cons,
    List.not_mem_nil, or_false, hodd, true_and]
  omega

end CollatzResearch
