import CollatzResearch.FamilyDescent

/-! Generated from experiments/r09/replay-manifest.json; do not edit. -/
namespace CollatzResearch

def r09Family : ResidueFamily := ⟨256, 3, 1⟩
def r09Chain : List ResidueFamily := [⟨128, 5, 0⟩, ⟨8, 1, 0⟩]

theorem r09_residue_three_descends (n : Nat) (hn : r09Family.Contains n) :
    EventuallyDescends n := by
  have hr : n % 256 = 3 := hn.2.2.2
  have hbound : 1 ≤ n := by
    have hm := Nat.mod_le n 256
    omega
  apply checkWord_sound ⟨256, 3, 1⟩ [1, 4] r09Chain (by decide)
  exact ⟨hn.1, hn.2.1, hbound, hr⟩

#print axioms r09_residue_three_descends

def r09Family_seven : ResidueFamily := ⟨256, 7, 1⟩
def r09Chain_seven : List ResidueFamily := [⟨128, 11, 0⟩, ⟨64, 17, 0⟩, ⟨16, 13, 0⟩, ⟨2, 1, 0⟩]

theorem r09_residue_seven_descends (n : Nat) (hn : r09Family_seven.Contains n) :
    EventuallyDescends n := by
  have hr : n % 256 = 7 := hn.2.2.2
  have hbound : 2 ≤ n := by
    have hm := Nat.mod_le n 256
    omega
  apply checkWord_sound ⟨256, 7, 2⟩ [1, 1, 2, 3] r09Chain_seven (by decide)
  exact ⟨hn.1, hn.2.1, hbound, hr⟩

#print axioms r09_residue_seven_descends

def r09Family_eleven : ResidueFamily := ⟨256, 11, 1⟩
def r09Chain_eleven : List ResidueFamily := [⟨128, 17, 0⟩, ⟨32, 13, 0⟩, ⟨4, 1, 0⟩]

theorem r09_residue_eleven_descends (n : Nat) (hn : r09Family_eleven.Contains n) :
    EventuallyDescends n := by
  have hr : n % 256 = 11 := hn.2.2.2
  have hbound : 1 ≤ n := by
    have hm := Nat.mod_le n 256
    omega
  apply checkWord_sound ⟨256, 11, 1⟩ [1, 2, 3] r09Chain_eleven (by decide)
  exact ⟨hn.1, hn.2.1, hbound, hr⟩

#print axioms r09_residue_eleven_descends

def r09Family_forty_three : ResidueFamily := ⟨256, 43, 1⟩
def r09Chain_forty_three : List ResidueFamily := [⟨128, 65, 0⟩, ⟨32, 17, 0⟩, ⟨8, 5, 0⟩]

theorem r09_residue_forty_three_descends (n : Nat) (hn : r09Family_forty_three.Contains n) :
    EventuallyDescends n := by
  have hr : n % 256 = 43 := hn.2.2.2
  have hbound : 5 ≤ n := by
    have hm := Nat.mod_le n 256
    omega
  apply checkWord_sound ⟨256, 43, 5⟩ [1, 2, 2] r09Chain_forty_three (by decide)
  exact ⟨hn.1, hn.2.1, hbound, hr⟩

#print axioms r09_residue_forty_three_descends
end CollatzResearch
