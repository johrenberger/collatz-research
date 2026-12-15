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

end CollatzResearch

#print axioms CollatzResearch.macro_prefix
#print axioms CollatzResearch.macro_endpoint
#print axioms CollatzResearch.macro_prefix_valuation
#print axioms CollatzResearch.macro_representation
