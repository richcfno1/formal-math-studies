import URT.Forward
import URT.Reverse
import URT.Wide
import URT.Finite.C6
import URT.Finite.C7
import URT.Finite.C8
import URT.Finite.C9
import URT.Finite.C10
import URT.Finite.C11
import URT.Finite.C12

namespace URT
open Finite

theorem clocks (n : Nat) (h : 6 ≤ n) : Nonempty (Clock n) := by
  by_cases big : 13 ≤ n
  · exact wide _ big
  rcases (show n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact upgrade h (by decide) base6
  · exact upgrade h (by decide) base7
  · exact upgrade h (by decide) base8
  · exact upgrade h (by decide) base9
  · exact upgrade h (by decide) base10
  · exact upgrade h (by decide) base11
  · exact upgrade h (by decide) base12

theorem Layout.upper {n : Nat} (g : Layout n) : Upper (g.A+2) := by
  let u : Nat → Fin (g.A+2) := fun i => ⟨g.word i, g.bound i⟩
  refine ⟨u,?_⟩
  intro i p r hr hp e
  rw [Nat.add_sub_cancel]
  rcases e with h|h
  · exact g.forward (i:=i) hr hp (fun j hj => congrArg Fin.val (h j hj))
  · exact g.backward (i:=i) hr hp (fun j hj => congrArg Fin.val (h j hj))

/-- The infinite upper-bound construction for the range beyond Theorem 5. -/
theorem large_upper (k : Nat) (hk : 22 ≤ k) : Upper k := by
  let n := (k-2)/3
  let d := (k-2)%3
  have hn : 6≤n := by unfold n; omega
  obtain ⟨bits⟩ := clocks n hn
  let g : Layout n := ⟨d,hn,by unfold d; omega,bits⟩
  have e : k = g.A+2 := by change k = 3*n+d+2; unfold n d; omega
  exact e.symm ▸ g.upper

end URT
