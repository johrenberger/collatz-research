import CollatzResearch.FamilyDescent

/-! Generated from experiments/r09/replay-manifest.json; do not edit. -/
namespace CollatzResearch

def r09Family : ResidueFamily := ⟨256, 3, 1⟩
def r09Chain : List ResidueFamily := [⟨128, 5, 0⟩, ⟨8, 1, 0⟩]

theorem r09_residue_three_descends (n : Nat) (hn : r09Family.Contains n) :
    EventuallyDescends n :=
  checkWord_sound r09Family [1, 4] r09Chain (by decide) n hn

#print axioms r09_residue_three_descends
end CollatzResearch
