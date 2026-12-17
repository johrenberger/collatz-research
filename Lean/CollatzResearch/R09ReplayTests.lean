import CollatzResearch.R09Replay

namespace CollatzResearch

example : r09Family_seven.Contains 7 := by decide
example : r09Family_eleven.Contains 11 := by decide
example : r09Family_forty_three.Contains 43 := by decide
example : EventuallyDescends 7 := r09_residue_seven_descends 7 (by decide)
example : EventuallyDescends 11 := r09_residue_eleven_descends 11 (by decide)
example : EventuallyDescends 43 := r09_residue_forty_three_descends 43 (by decide)
example : ¬ r09Family_seven.Contains 11 := by decide
example : ¬ r09Family_eleven.Contains 7 := by decide
example : ¬ r09Family_forty_three.Contains 0 := by decide
example (n : Nat) (h : r09Family_seven.Contains n) : EventuallyDescends n :=
  r09_residue_seven_descends n h
example (n : Nat) (h : r09Family_eleven.Contains n) : EventuallyDescends n :=
  r09_residue_eleven_descends n h
example (n : Nat) (h : r09Family_forty_three.Contains n) : EventuallyDescends n :=
  r09_residue_forty_three_descends n h
end CollatzResearch
