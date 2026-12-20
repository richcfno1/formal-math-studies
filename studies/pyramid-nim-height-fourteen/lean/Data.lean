import Load
namespace Pyramid
noncomputable def plane0 : Nat := literal% 0
noncomputable def plane1 : Nat := literal% 1
noncomputable def plane2 : Nat := literal% 2
noncomputable def plane3 : Nat := literal% 3

noncomputable def color (g : Nat) : Nat :=
  let b := g+1
  let u := plane0 ||| plane1 ||| plane2 ||| plane3
  let f := fun (p i : Nat) => if b.testBit i then p else u ^^^ p
  f plane0 0 &&& f plane1 1 &&& f plane2 2 &&& f plane3 3


-- Candidate reverse sweeps. Each equality is proved in Certificate.lean.
noncomputable def reverse0 : Nat := literal% 4
noncomputable def reverse1 : Nat := literal% 5
noncomputable def reverse2 : Nat := literal% 6
noncomputable def reverse3 : Nat := literal% 7
noncomputable def reverse4 : Nat := literal% 8
noncomputable def reverse5 : Nat := literal% 9
noncomputable def reverse6 : Nat := literal% 10
noncomputable def reverse7 : Nat := literal% 11
noncomputable def reverse8 : Nat := literal% 12
noncomputable def reverse9 : Nat := literal% 13
noncomputable def reverse10 : Nat := literal% 14

end Pyramid
