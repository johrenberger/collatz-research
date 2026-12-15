import CollatzResearch.FixedDepthDescent

/-! R10: a parameterized ascent prefix. This is not a convergence result. -/
namespace CollatzResearch

def macroStart (a u : Nat) : Nat := 2 ^ a * u - 1

/-- The plus-one form avoids truncated subtraction. -/
theorem macro_prefix (a u j : Nat) (hu : 0 < u) (hj : j < a) :
    trajectory (macroStart a u) j + 1 = 3 ^ j * 2 ^ (a - j) * u := by
  induction j with
  | zero =>
      have hp : 0 < 2 ^ a * u := by positivity
      simp only [trajectory_zero, pow_zero, Nat.sub_zero, Nat.one_mul]
      unfold macroStart
      omega
  | succ j ih =>
      have hi := ih (by omega)
      have hp : 2 ^ (a - j) = 2 * 2 ^ (a - j - 1) := two_pow_pred _ (by omega)
      set Y := 3 ^ j * 2 ^ (a - j - 1) * u with hYdef
      have hY : 0 < Y := by rw [hYdef]; positivity
      have hx : trajectory (macroStart a u) j + 1 = 2 * Y := by rw [hi, hYdef, hp]; ring
      have heven : ∃ r, Y = 2 * r := by
        refine ⟨3 ^ j * 2 ^ (a - j - 2) * u, ?_⟩
        have h2 := two_pow_pred (a - j - 1) (by omega)
        rw [hYdef, h2]
        have hh : a - j - 1 - 1 = a - j - 2 := by omega
        rw [hh]
        ring
      have hs := acceleratedStep_of_two_mul _ Y hY hx heven
      rw [trajectory_succ, hs]
      have he : a - (j + 1) = a - j - 1 := by omega
      rw [he, Nat.pow_succ']
      rw [hYdef] at *
      have hpos : 0 < 3 * (3 ^ j * 2 ^ (a - j - 1) * u) := by positivity
      have heq : 3 * (3 ^ j * 2 ^ (a - j - 1) * u) = 3 * 3 ^ j * 2 ^ (a - j - 1) * u := by ring
      omega

/-- The endpoint of the unbounded prefix. -/
theorem macro_endpoint (a u : Nat) (ha : 0 < a) (hu : 0 < u) :
    trajectory (macroStart a u) (a - 1) = 2 * 3 ^ (a - 1) * u - 1 := by
  have h := macro_prefix a u (a - 1) hu (by omega)
  have he : a - (a - 1) = 1 := by omega
  rw [he] at h
  simp only [pow_one] at h
  have hp : 0 < 2 * 3 ^ (a - 1) * u := by positivity
  have heq : 3 ^ (a - 1) * 2 * u = 2 * 3 ^ (a - 1) * u := by ring
  omega

/-- The prefix transitions have valuation exactly one. -/
theorem macro_prefix_valuation (a u j : Nat) (hu : 0 < u) (hj : j + 1 < a) :
    twoAdicValuation (3 * trajectory (macroStart a u) j + 1) = 1 := by
  have hi := macro_prefix a u j hu (by omega)
  have hp : 2 ^ (a - j) = 2 * 2 ^ (a - j - 1) := two_pow_pred _ (by omega)
  set Y := 3 ^ j * 2 ^ (a - j - 1) * u with hYdef
  have hY : 0 < Y := by rw [hYdef]; positivity
  have hx : trajectory (macroStart a u) j + 1 = 2 * Y := by rw [hi, hYdef, hp]; ring
  have heven : ∃ r, Y = 2 * r := by
    refine ⟨3 ^ j * 2 ^ (a - j - 2) * u, ?_⟩
    have h2 := two_pow_pred (a - j - 1) (by omega)
    rw [hYdef, h2]
    have hh : a - j - 1 - 1 = a - j - 2 := by omega
    rw [hh]
    ring
  have hodd := odd_of_three_mul_even_sub_one hY heven
  have hfac := step_fac (trajectory (macroStart a u) j) Y hY hx
  have hfac2 : 3 * trajectory (macroStart a u) j + 1 = 2 ^ 1 * (3 * Y - 1) := by
    rw [hfac]
    norm_num
  exact twoAdicValuation_of_odd_factorization _ 1 _ hfac2 hodd

/-- Every odd natural has the macro-start representation. -/
theorem macro_representation (n : Nat) (hn : Odd n) :
    ∃ a u, 0 < a ∧ 0 < u ∧ Odd u ∧ n = macroStart a u := by
  obtain ⟨a, u, huodd, hupos, heq, _⟩ := exists_odd_normalization (n + 1) (by omega)
  have ha : 0 < a := by
    by_contra h
    have hz : a = 0 := by omega
    subst a
    simp only [pow_zero, one_mul] at heq
    obtain ⟨k, hk⟩ := hn
    obtain ⟨l, hl⟩ := huodd
    omega
  refine ⟨a, u, ha, hupos, huodd, ?_⟩
  unfold macroStart
  omega

/-- The numerator after the ascent prefix, with exact natural subtraction. -/
theorem macro_endpoint_numerator (a u : Nat) (ha : 0 < a) (hu : 0 < u) :
    3 * trajectory (macroStart a u) (a - 1) + 1 = 2 * (3 ^ a * u - 1) := by
  have h := macro_prefix a u (a - 1) hu (by omega)
  have he : a - (a - 1) = 1 := by omega
  rw [he] at h
  simp only [pow_one] at h
  have hpos : 0 < 3 ^ (a - 1) * u := by positivity
  have hpow : 3 ^ a = 3 * 3 ^ (a - 1) := by
    have heq : a = (a - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ']
  rw [hpow]
  have hx : trajectory (macroStart a u) (a - 1) + 1 = 2 * (3 ^ (a - 1) * u) := by
    rw [h]; ring
  have hs := step_fac _ (3 ^ (a - 1) * u) hpos hx
  have hm : 3 * 3 ^ (a - 1) * u = 3 * (3 ^ (a - 1) * u) := by ring
  rw [hm]
  exact hs

/-- Factoring an odd part fixes the exact two-adic valuation. -/
theorem valuation_pow_two_mul_odd (a u : Nat) (hu : Odd u) :
    twoAdicValuation (2 ^ a * u) = a := by
  have hu0 : u ≠ 0 := by
    have h := Nat.odd_iff.mp hu
    omega
  have hnot : ¬ 2 ∣ u := by
    have h := Nat.odd_iff.mp hu
    intro hd
    have hm := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  unfold twoAdicValuation
  rw [Nat.factorization_mul (by positivity) hu0]
  simp only [Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hnot]
  omega

/-- The parameter `a` is exactly the two-adic valuation of `n + 1`. -/
theorem macro_representation_exact (n : Nat) (hn : Odd n) :
    ∃ u, 0 < u ∧ Odd u ∧
      n = macroStart (twoAdicValuation (n + 1)) u := by
  obtain ⟨a, u, ha, hu, ho, he⟩ := macro_representation n hn
  have hp : 0 < 2 ^ a * u := by positivity
  have heq : n + 1 = 2 ^ a * u := by unfold macroStart at he; omega
  have hv : twoAdicValuation (n + 1) = a := by
    rw [heq]; exact valuation_pow_two_mul_odd a u ho
  exact ⟨u, hu, ho, by rw [hv]; exact he⟩

/-- Exact next transition; `b` is the valuation of `3^a*u - 1`. -/
theorem macro_contracted_transition (a u : Nat) (ha : 0 < a) (hu : 0 < u)
    (huodd : Odd u) :
    ∃ b v, 0 < b ∧ Odd v ∧ 0 < v ∧
      3 ^ a * u - 1 = 2 ^ b * v ∧
      twoAdicValuation (3 * trajectory (macroStart a u) (a - 1) + 1) = b + 1 ∧
      trajectory (macroStart a u) a = v := by
  have ho : Odd (3 ^ a * u) := (show Odd (3 : Nat) by decide).pow.mul huodd
  have hm := Nat.odd_iff.mp ho
  have h3 : 3 ≤ 3 ^ a := Nat.le_pow (by omega)
  have hp : 0 < 3 ^ a * u - 1 := by
    have hmul := Nat.mul_le_mul_right u h3
    omega
  obtain ⟨b, v, hvodd, hvpos, hfac, _⟩ := exists_odd_normalization (3 ^ a * u - 1) hp
  have hb : 0 < b := by
    by_contra hb
    have hz : b = 0 := by omega
    subst b
    simp only [pow_zero, one_mul] at hfac
    have hvmod := Nat.odd_iff.mp hvodd
    omega
  have hn := macro_endpoint_numerator a u ha hu
  have heq : 3 * trajectory (macroStart a u) (a - 1) + 1 = 2 ^ (b + 1) * v := by
    rw [hn, hfac, Nat.pow_succ]
    ring
  have hv := twoAdicValuation_of_odd_factorization _ _ _ heq hvodd
  have hs := acceleratedStep_of_odd_factorization _ _ _ heq hvodd
  have hidx : a = (a - 1) + 1 := by omega
  refine ⟨b, v, hb, hvodd, hvpos, hfac, hv, ?_⟩
  calc
    trajectory (macroStart a u) a = trajectory (macroStart a u) ((a - 1) + 1) := by rw [← hidx]
    _ = v := by rw [trajectory_succ, hs]

/-- The factor exponent is exactly the retained valuation of the contracted numerator. -/
theorem macro_contracted_transition_exact (a u : Nat) (ha : 0 < a) (hu : 0 < u)
    (huodd : Odd u) :
    ∃ b v, b = twoAdicValuation (3 ^ a * u - 1) ∧ 0 < b ∧ Odd v ∧ 0 < v ∧
      3 ^ a * u - 1 = 2 ^ b * v ∧
      twoAdicValuation (3 * trajectory (macroStart a u) (a - 1) + 1) = b + 1 ∧
      trajectory (macroStart a u) a = v := by
  obtain ⟨b, v, hb, hvodd, hvpos, hfac, hval, hstep⟩ :=
    macro_contracted_transition a u ha hu huodd
  have hv : twoAdicValuation (3 ^ a * u - 1) = b := by
    rw [hfac]; exact valuation_pow_two_mul_odd b v hvodd
  exact ⟨b, v, hv.symm, hb, hvodd, hvpos, hfac, hval, hstep⟩

/-- The next valuation is at least two, uniformly in `a` and odd `u`. -/
theorem macro_endpoint_valuation_ge_two (a u : Nat) (ha : 0 < a) (hu : 0 < u)
    (huodd : Odd u) :
    2 ≤ twoAdicValuation (3 * trajectory (macroStart a u) (a - 1) + 1) := by
  obtain ⟨b, v, hb, hvodd, hvpos, hfac, hval, hstep⟩ :=
    macro_contracted_transition a u ha hu huodd
  omega

/-- Exact residual inequality: a contracted block descends iff this arithmetic inequality holds. -/
theorem macro_descent_iff (a u b v : Nat) (hfac : 3 ^ a * u - 1 = 2 ^ b * v)
    (hstep : trajectory (macroStart a u) a = v) :
    trajectory (macroStart a u) a < macroStart a u ↔
      3 ^ a * u - 1 < 2 ^ b * (2 ^ a * u - 1) := by
  rw [hstep, hfac]
  unfold macroStart
  exact (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ b)).symm

/-- Composition with R03/R07: the explicit residual inequality gives a descent witness. -/
theorem macro_eventually_descends (a u : Nat) (ha : 0 < a) (hu : 0 < u)
    (huodd : Odd u)
    (hineq : 3 ^ a * u - 1 < 2 ^ twoAdicValuation (3 ^ a * u - 1) * (2 ^ a * u - 1)) :
    EventuallyDescends (macroStart a u) := by
  obtain ⟨b, v, hbval, hb, hvodd, hvpos, hfac, hval, hstep⟩ :=
    macro_contracted_transition_exact a u ha hu huodd
  have hineq' : 3 ^ a * u - 1 < 2 ^ b * (2 ^ a * u - 1) := by
    rw [hbval]; exact hineq
  exact ⟨a, ha, by rw [hstep]; exact hvpos,
    (macro_descent_iff a u b v hfac hstep).mpr hineq'⟩

end CollatzResearch

#print axioms CollatzResearch.macro_prefix
#print axioms CollatzResearch.macro_endpoint
#print axioms CollatzResearch.macro_prefix_valuation
#print axioms CollatzResearch.macro_representation

#print axioms CollatzResearch.macro_endpoint_numerator
#print axioms CollatzResearch.valuation_pow_two_mul_odd
#print axioms CollatzResearch.macro_representation_exact
#print axioms CollatzResearch.macro_contracted_transition
#print axioms CollatzResearch.macro_contracted_transition_exact
#print axioms CollatzResearch.macro_endpoint_valuation_ge_two
#print axioms CollatzResearch.macro_descent_iff

#print axioms CollatzResearch.macro_eventually_descends
