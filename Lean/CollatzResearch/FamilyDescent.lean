import Mathlib.Data.Nat.ModEq
import CollatzResearch.BranchWordSemantics
import CollatzResearch.DescentToConvergence

/-! R07 residue-family descent semantics and sound finite checks.
No universal cover or global convergence is asserted. -/
namespace CollatzResearch

structure ResidueFamily where
  modulus : Nat
  residue : Nat
  lowerBound : Nat

def ResidueFamily.Contains (f : ResidueFamily) (n : Nat) : Prop :=
  0 < n ∧ Odd n ∧ f.lowerBound ≤ n ∧ n % f.modulus = f.residue

/-- A nonempty family with positive modulus is unbounded, hence is not
merely a finite sample. The factor two preserves oddness for any modulus. -/
theorem ResidueFamily.unbounded (f : ResidueFamily)
    (hm : 0 < f.modulus) (nonempty : ∃ n, f.Contains n) :
    ∀ B, ∃ n, B ≤ n ∧ f.Contains n := by
  obtain ⟨n, hn⟩ := nonempty
  intro B
  let x := n + (2 * B) * f.modulus
  have hlarge : B ≤ x := by
    dsimp [x]
    nlinarith
  have hodd : Odd x := by
    apply Nat.odd_iff.mpr
    have ho := Nat.odd_iff.mp hn.2.1
    dsimp [x]
    simp [Nat.add_mod, Nat.mul_mod, ho]
  have hres : x % f.modulus = f.residue := by
    dsimp [x]
    simpa using hn.2.2.2
  exact ⟨x, hlarge, by exact ⟨by dsimp [x]; exact Nat.lt_of_lt_of_le hn.1 (Nat.le_add_right _ _), hodd,
    by dsimp [x]; exact Nat.le_add_right_of_le hn.2.2.1, hres⟩⟩

/-- The extra bit is essential: the remainder modulo `2^(k+1)` is
exactly `2^k`, not merely zero modulo `2^k`. -/
theorem valuation_of_exact_remainder (n k : Nat)
    (h : (3 * n + 1) % (2 ^ (k + 1)) = 2 ^ k) :
    twoAdicValuation (3 * n + 1) = k := by
  have hp : (2 : Nat) ^ k ∣ 2 ^ (k + 1) := by
    exact pow_dvd_pow 2 (Nat.le_succ k)
  have hd : 2 ^ k ∣ 3 * n + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have hh := congrArg (fun x : Nat => x % (2 ^ k)) h
    rw [Nat.mod_mod_of_dvd _ hp] at hh
    simpa using hh
  have hnd : ¬ 2 ^ (k + 1) ∣ 3 * n + 1 := by
    intro hh
    have hz := Nat.mod_eq_zero_of_dvd hh
    rw [h] at hz
    have hp0 : 0 < (2 : Nat) ^ k := by positivity
    omega
  have hn : 3 * n + 1 ≠ 0 := by omega
  have hlo : k ≤ twoAdicValuation (3 * n + 1) := by
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hd
  have hhi : ¬ k + 1 ≤ twoAdicValuation (3 * n + 1) := by
    intro hh
    exact hnd ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr hh)
  omega

/-- A finite residue check: the family modulus must contain the entire extra
valuation bit, and the specified residue must have the exact remainder. -/
def checkExactValuation (f : ResidueFamily) (k : Nat) : Bool :=
  decide (2 ^ (k + 1) ∣ f.modulus ∧
    (3 * f.residue + 1) % (2 ^ (k + 1)) = 2 ^ k)

theorem checkExactValuation_sound (f : ResidueFamily) (k n : Nat)
    (hc : checkExactValuation f k = true) (hn : f.Contains n) :
    twoAdicValuation (3 * n + 1) = k := by
  have hc' : 2 ^ (k + 1) ∣ f.modulus ∧
      (3 * f.residue + 1) % (2 ^ (k + 1)) = 2 ^ k := by
    exact of_decide_eq_true hc
  have hmod : n % (2 ^ (k + 1)) = f.residue % (2 ^ (k + 1)) := by
    have hh := congrArg (fun x : Nat => x % (2 ^ (k + 1))) hn.2.2.2
    rw [Nat.mod_mod_of_dvd _ hc'.1] at hh
    exact hh
  apply valuation_of_exact_remainder
  calc
    (3 * n + 1) % (2 ^ (k + 1)) =
        (3 * f.residue + 1) % (2 ^ (k + 1)) := by
          exact (Nat.ModEq.mul_left 3 hmod).add_right 1
    _ = 2 ^ k := hc'.2

/-- The affine slope is checked at the lower bound and has negative
slope relative to the denominator for every larger input. -/
def checkAffineDescent (f : ResidueFamily) (word : BranchWord) : Bool :=
  decide (0 < word.length ∧ 3 ^ word.length < 2 ^ word.valuationSum ∧
    3 ^ word.length * f.lowerBound + word.offset <
      2 ^ word.valuationSum * f.lowerBound)

theorem checkAffineDescent_sound (f : ResidueFamily) (word : BranchWord)
    (hc : checkAffineDescent f word = true) (n : Nat) (hn : f.Contains n)
    (ha : word.appliesTo n) : EventuallyDescends n := by
  have h : 0 < word.length ∧ 3 ^ word.length < 2 ^ word.valuationSum ∧
      3 ^ word.length * f.lowerBound + word.offset <
        2 ^ word.valuationSum * f.lowerBound := of_decide_eq_true hc
  have hlt : 3 ^ word.length * n + word.offset < 2 ^ word.valuationSum * n := by
    nlinarith [Nat.mul_le_mul_right (n - f.lowerBound) h.2.1.le, hn.2.2.1]
  have ho : Odd (trajectory n word.length) :=
    DescentWitness.trajectory_odd n word.length hn.2.1
  have hp : 0 < trajectory n word.length := by
    have hh := Nat.odd_iff.mp ho
    omega
  exact ⟨word.length, h.1, hp, BranchWord.descent_criterion_nat word n ha hlt⟩

/-- Single-step finite checker. Longer words still require a separately
proved applicability witness; no finite samples are treated as such a proof. -/
def checkSingleStep (f : ResidueFamily) (k : ℕ+) : Bool :=
  checkExactValuation f k && checkAffineDescent f [k]

theorem checkSingleStep_sound (f : ResidueFamily) (k : ℕ+)
    (hc : checkSingleStep f k = true) :
    ∀ n, f.Contains n → EventuallyDescends n := by
  have hchecks : checkExactValuation f k = true ∧ checkAffineDescent f [k] = true := by
    simpa [checkSingleStep] using hc
  intro n hn
  have hv := checkExactValuation_sound f k n hchecks.1 hn
  have ho : Odd (acceleratedStep n) := acceleratedStep_odd_of_odd n hn.2.1
  have hmod : acceleratedStep n % 2 = 1 := Nat.odd_iff.mp ho
  have hp : 0 < acceleratedStep n := by omega
  have ha : BranchWord.appliesTo [k] n := by
    simp only [BranchWord.appliesTo]
    refine ⟨hn.1, Nat.odd_iff.mp hn.2.1, hv, ?_, ?_⟩
    · change 0 < (3 * n + 1) / 2 ^ (k : Nat)
      rw [← hv]
      exact hp
    · change (3 * n + 1) / 2 ^ (k : Nat) % 2 = 1
      rw [← hv]
      exact hmod
  exact checkAffineDescent_sound f [k] hchecks.2 n hn ha

/-- A finite transition records the residue class reached after one exact
valuation step.  The successor bound is zero; descent uses the original bound. -/
def checkTransition (f : ResidueFamily) (k : ℕ+) (g : ResidueFamily) : Bool :=
  checkExactValuation f k && decide
    (g.lowerBound = 0 ∧ g.residue < g.modulus ∧ 2 ^ (k : Nat) * g.modulus ∣ f.modulus ∧
      (3 * f.residue + 1) % (2 ^ (k : Nat) * g.modulus) =
        (2 ^ (k : Nat) * g.residue) % (2 ^ (k : Nat) * g.modulus))

theorem checkTransition_sound (f g : ResidueFamily) (k : ℕ+) (n : Nat)
    (hc : checkTransition f k g = true) (hn : f.Contains n) :
    twoAdicValuation (3 * n + 1) = k ∧
      g.Contains ((3 * n + 1) / 2 ^ (k : Nat)) := by
  have hchecks : checkExactValuation f k = true ∧
      (g.lowerBound = 0 ∧ g.residue < g.modulus ∧ 2 ^ (k : Nat) * g.modulus ∣ f.modulus ∧
      (3 * f.residue + 1) % (2 ^ (k : Nat) * g.modulus) =
        (2 ^ (k : Nat) * g.residue) % (2 ^ (k : Nat) * g.modulus)) := by
    simpa [checkTransition] using hc
  have hv := checkExactValuation_sound f k n hchecks.1 hn
  have hd : 2 ^ (k : Nat) ∣ 3 * n + 1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (by unfold twoAdicValuation at hv; omega)
  have hmod : n % (2 ^ (k : Nat) * g.modulus) =
      f.residue % (2 ^ (k : Nat) * g.modulus) := by
    have hh := congrArg (fun x : Nat => x % (2 ^ (k : Nat) * g.modulus)) hn.2.2.2
    rw [Nat.mod_mod_of_dvd _ hchecks.2.2.2.1] at hh
    exact hh
  have hcong : Nat.ModEq (2 ^ (k : Nat) * g.modulus) (3 * n + 1)
      (2 ^ (k : Nat) * g.residue) := by
    exact ((Nat.ModEq.mul_left 3 hmod).add_right 1).trans hchecks.2.2.2.2
  have hquot : ((3 * n + 1) / 2 ^ (k : Nat)) % g.modulus = g.residue % g.modulus := by
    apply Nat.ModEq.mul_left_cancel' (by positivity : (2 : Nat) ^ (k : Nat) ≠ 0)
    simpa [Nat.mul_div_cancel' hd] using hcong
  have ho : Odd (acceleratedStep n) := acceleratedStep_odd_of_odd n hn.2.1
  have hp : 0 < acceleratedStep n := by
    have hh := Nat.odd_iff.mp ho
    omega
  refine ⟨hv, ?_, ?_, ?_, ?_⟩
  · change 0 < (3 * n + 1) / 2 ^ (k : Nat)
    rw [← hv]
    exact hp
  · change Odd ((3 * n + 1) / 2 ^ (k : Nat))
    rw [← hv]
    exact ho
  · rw [hchecks.2.1]
    exact Nat.zero_le _
  · simpa [Nat.mod_eq_of_lt hchecks.2.2.1] using hquot

/-- The finite path supplies one checked successor class for every word step. -/
def checkPath : ResidueFamily → BranchWord → List ResidueFamily → Bool
  | _, [], [] => true
  | f, k :: ks, g :: gs => checkTransition f k g && checkPath g ks gs
  | _, _, _ => false

theorem checkPath_sound (word : BranchWord) :
    ∀ f chain n, checkPath f word chain = true → f.Contains n → word.appliesTo n := by
  induction word with
  | nil =>
      intro f chain n hc hn
      simp only [BranchWord.appliesTo]
      exact ⟨hn.1, Nat.odd_iff.mp hn.2.1⟩
  | cons k ks ih =>
      intro f chain n hc hn
      cases chain with
      | nil => simp [checkPath] at hc
      | cons g gs =>
          have hchecks : checkTransition f k g = true ∧ checkPath g ks gs = true := by
            simpa [checkPath] using hc
          have ht := checkTransition_sound f g k n hchecks.1 hn
          simp only [BranchWord.appliesTo]
          exact ⟨hn.1, Nat.odd_iff.mp hn.2.1, ht.1, ih g gs _ hchecks.2 ht.2⟩

/-- Finite data proves applicability of every word step and the strict
whole-word affine descent bound. -/
def checkWord (f : ResidueFamily) (word : BranchWord)
    (chain : List ResidueFamily) : Bool :=
  checkPath f word chain && checkAffineDescent f word

theorem checkWord_sound (f : ResidueFamily) (word : BranchWord)
    (chain : List ResidueFamily) (hc : checkWord f word chain = true) :
    ∀ n, f.Contains n → EventuallyDescends n := by
  have hchecks : checkPath f word chain = true ∧ checkAffineDescent f word = true := by
    simpa [checkWord] using hc
  intro n hn
  exact checkAffineDescent_sound f word hchecks.2 n hn
    (checkPath_sound word f chain n hchecks.1 hn)

/-- A proof-carrying sufficient condition, not a decision procedure. -/
structure FamilyDescentEvidence (f : ResidueFamily) where
  word : BranchWord
  positiveLength : 0 < word.length
  applicable : ∀ n, f.Contains n → word.appliesTo n
  positiveEndpoint : ∀ n, f.Contains n → 0 < trajectory n word.length
  strictAffine : ∀ n, f.Contains n →
    3 ^ word.length * n + word.offset < 2 ^ word.valuationSum * n

theorem FamilyDescentEvidence.sound {f : ResidueFamily}
    (e : FamilyDescentEvidence f) : ∀ n, f.Contains n → EventuallyDescends n := by
  intro n hn
  exact ⟨e.word.length, e.positiveLength, e.positiveEndpoint n hn,
    BranchWord.descent_criterion_nat e.word n (e.applicable n hn) (e.strictAffine n hn)⟩

instance (f : ResidueFamily) (n : Nat) : Decidable (f.Contains n) := by
  exact decidable_of_iff
    (0 < n ∧ n % 2 = 1 ∧ f.lowerBound ≤ n ∧ n % f.modulus = f.residue)
    (by simp only [ResidueFamily.Contains, Nat.odd_iff])

/-- Each prefix entry records its own positive-length, positive, strict
trajectory witness; coverage is checked against every number below the bound. -/
def checkException (entry : Nat × Nat) : Bool :=
  decide (0 < entry.2 ∧ 0 < trajectory entry.1 entry.2 ∧
    trajectory entry.1 entry.2 < entry.1)

def checkPrefix (f : ResidueFamily) (threshold : Nat)
    (entries : List (Nat × Nat)) : Bool :=
  entries.all checkException &&
    (List.range (threshold - f.lowerBound)).all (fun offset =>
      let n := f.lowerBound + offset
      decide (f.Contains n → n ∈ entries.map Prod.fst))

theorem checkPrefix_sound (f : ResidueFamily) (threshold : Nat)
    (entries : List (Nat × Nat)) (hc : checkPrefix f threshold entries = true) :
    ∀ n, f.Contains n → n < threshold → EventuallyDescends n := by
  have hchecks : entries.all checkException = true ∧
      (List.range (threshold - f.lowerBound)).all (fun offset =>
        let n := f.lowerBound + offset
        decide (f.Contains n → n ∈ entries.map Prod.fst)) = true := by
    simpa [checkPrefix] using hc
  intro n hn hlt
  have hoffset : n - f.lowerBound < threshold - f.lowerBound := by
    have hlower := hn.2.2.1
    omega
  have hcover := (List.all_eq_true.mp hchecks.2) (n - f.lowerBound)
    (List.mem_range.mpr hoffset)
  have hmem : n ∈ entries.map Prod.fst := by
    have h := (of_decide_eq_true hcover)
    rw [Nat.add_sub_of_le hn.2.2.1] at h
    exact h hn
  obtain ⟨entry, he, heq⟩ := List.mem_map.mp hmem
  have hevalid := (List.all_eq_true.mp hchecks.1) entry he
  have hw : 0 < entry.2 ∧ 0 < trajectory entry.1 entry.2 ∧
      trajectory entry.1 entry.2 < entry.1 := of_decide_eq_true hevalid
  subst n
  exact ⟨entry.2, hw⟩

/-- The separately checked prefix composes with the checked single-step
tail, whose lower bound is the larger of the family bound and threshold. -/
theorem checked_prefix_and_tail_sound (f : ResidueFamily) (threshold : Nat)
    (entries : List (Nat × Nat)) (k : ℕ+)
    (hp : checkPrefix f threshold entries = true)
    (ht : checkSingleStep { f with lowerBound := max f.lowerBound threshold } k = true) :
    ∀ n, f.Contains n → EventuallyDescends n := by
  intro n hn
  by_cases h : n < threshold
  · exact checkPrefix_sound f threshold entries hp n hn h
  · have htail : ({ f with lowerBound := max f.lowerBound threshold } :
        ResidueFamily).Contains n := by
      exact ⟨hn.1, hn.2.1, max_le hn.2.2.1 (Nat.le_of_not_gt h), hn.2.2.2⟩
    exact checkSingleStep_sound _ k ht n htail

/-- The checked exceptional prefix composes with any checked branch-word tail. -/
theorem checked_prefix_and_word_sound (f : ResidueFamily) (threshold : Nat)
    (entries : List (Nat × Nat)) (word : BranchWord) (chain : List ResidueFamily)
    (hp : checkPrefix f threshold entries = true)
    (ht : checkWord { f with lowerBound := max f.lowerBound threshold } word chain = true) :
    ∀ n, f.Contains n → EventuallyDescends n := by
  intro n hn
  by_cases h : n < threshold
  · exact checkPrefix_sound f threshold entries hp n hn h
  · have htail : ({ f with lowerBound := max f.lowerBound threshold } :
        ResidueFamily).Contains n := by
      exact ⟨hn.1, hn.2.1, max_le hn.2.2.1 (Nat.le_of_not_gt h), hn.2.2.2⟩
    exact checkWord_sound _ word chain ht n htail

/-- A cover is a hypothesis; overlap is permitted and does not imply coverage. -/
theorem universalOddDescent_of_family_cover
    (families : List ResidueFamily)
    (cover : ∀ n, Odd n → 1 < n → ∃ f ∈ families, f.Contains n)
    (sound : ∀ f ∈ families, ∀ n, f.Contains n → EventuallyDescends n) :
    UniversalOddDescent := by
  intro n hn hgt
  obtain ⟨f, hf, hmem⟩ := cover n hn hgt
  exact sound f hf n hmem

/-- The prefix must enumerate every family member below the threshold; each
listed value has its own descent evidence. Nothing is silently discarded. -/
theorem family_descent_with_prefix (f : ResidueFamily) (threshold : Nat)
    (exceptions : List Nat)
    (prefix_complete : ∀ n, f.Contains n → n < threshold → n ∈ exceptions)
    (prefix_sound : ∀ n, n ∈ exceptions → EventuallyDescends n)
    (tail_sound : ∀ n, f.Contains n → threshold ≤ n → EventuallyDescends n) :
    ∀ n, f.Contains n → EventuallyDescends n := by
  intro n hn
  by_cases h : n < threshold
  · exact prefix_sound n (prefix_complete n hn h)
  · exact tail_sound n hn (Nat.le_of_not_gt h)

/-- The singleton cover restates universal descent; it does not discharge it. -/
theorem universalOddDescent_of_singleton (h : UniversalOddDescent) :
    UniversalOddDescent := by
  apply universalOddDescent_of_family_cover [⟨2, 1, 3⟩]
  · intro n ho hn
    refine ⟨⟨2, 1, 3⟩, by simp, ?_⟩
    exact ⟨by omega, ho, by change 3 ≤ n; have hh := Nat.odd_iff.mp ho; omega, Nat.odd_iff.mp ho⟩
  · intro f hf n hn
    simp only [List.mem_singleton] at hf
    subst f
    exact h n hn.2.1 (by have hh : 3 ≤ n := hn.2.2.1; omega)

end CollatzResearch
