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

end Pyramid
