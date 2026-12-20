import Route

namespace Avoid
namespace Lengths

structure Frame (C : Lengths) (d a b c : I) : Prop where
  diff : d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
  complete : ∀ i, i=d ∨ i=a ∨ i=b ∨ i=c
  total : C.size = C.l a + C.l b + C.l c + C.l d

variable {C : Lengths} {o : Bool} {d a b c : I} {x : ℕ}

theorem Frame.rotate (u : C.Frame d a b c) : C.Frame d b c a := by
  obtain ⟨hd,hc,ht⟩ := u
  exact ⟨by grind,fun i => by have := hc i; grind,by omega⟩

def traverses (C : Lengths) (o : Bool) (x : ℕ) (d a b c i : I) (z : ℕ) :=
  ∃ t < C.size, Same (C.run o x d a b c t,C.run o x d a b c (t+1)) (C.move o i z)

theorem onA (u : C.Frame d a b c) (hx : x ≤ C.l d)
    {z : ℕ} (hz : z < C.l a) : C.traverses o x d a b c a z := by
  have := u.total
  refine ⟨x+z,by omega,Or.inl ?_⟩
  rw [legA (by omega) (by omega), legA (by omega) (by omega), show x+z-x=z by omega,
      show x+z+1-x=z+1 by omega]
  rfl

theorem onB (u : C.Frame d a b c) (hx : x ≤ C.l d)
    {z : ℕ} (hz : z < C.l b) : C.traverses o x d a b c b z := by
  have := u.total
  let t := x+C.l a+C.l b-z-1
  have lo : x+C.l a ≤ t := by unfold t; omega
  have hi : t+1 ≤ x+C.l a+C.l b := by unfold t; omega
  refine ⟨t,by omega,Or.inr ?_⟩
  rw [legB lo (by omega),legB (by omega) hi,
      show x+C.l a+C.l b-t=z+1 by unfold t; omega,
      show x+C.l a+C.l b-(t+1)=z by unfold t; omega]
  rfl

theorem onC (u : C.Frame d a b c) (hx : x ≤ C.l d)
    {z : ℕ} (hz : z < C.l c) : C.traverses o x d a b c c z := by
  have := u.total
  let t := x+C.l a+C.l b+z
  have lo : x+C.l a+C.l b ≤ t := by unfold t; omega
  have hi : t+1 ≤ x+C.l a+C.l b+C.l c := by unfold t; omega
  refine ⟨t,by omega,Or.inl ?_⟩
  rw [legC lo (by omega),legC (by omega) hi,show t-(x+C.l a+C.l b)=z by unfold t; omega,
      show t+1-(x+C.l a+C.l b)=z+1 by unfold t; omega]
  rfl

theorem onD (u : C.Frame d a b c) (hx : x ≤ C.l d)
    {z : ℕ} (hz : z < C.l d) : C.traverses o x d a b c d z := by
  have := u.total
  by_cases h : z < x
  · refine ⟨x-z-1,by omega,Or.inr ?_⟩
    let t := x-z-1
    change (C.run o x d a b c t,C.run o x d a b c (t+1)) = _
    rw [run,ite_eq_left (by unfold t; omega),run,ite_eq_left (by unfold t; omega),
      show x-t=z+1 by unfold t; omega,show x-(t+1)=z by unfold t; omega]
    rfl
  · let t := x+C.size-z-1
    have lo : x+C.l a+C.l b+C.l c ≤ t := by unfold t; omega
    refine ⟨t,by unfold t; omega,Or.inr ?_⟩
    rw [legD lo,legD (by omega),
      show x+C.l a+C.l b+C.l c+C.l d-t=z+1 by unfold t; omega,
      show x+C.l a+C.l b+C.l c+C.l d-(t+1)=z by unfold t; omega]
    rfl

theorem run_circuit (u : C.Frame d a b c) (hx : x ≤ C.l d) :
    Circuit C.graph C.size (C.loc o d x) (C.run o x d a b c) := by
  have sz := u.total
  refine build C.edges ?_ ?_ ?_
  · simp [run]
  · rw [legD (by omega),show x+C.l a+C.l b+C.l c+C.l d-C.size=x by omega]
  · intro e
    obtain ⟨z,hz,he⟩ := C.each o e
    have tr : C.traverses o x d a b c e.1 z := by
      rcases u.complete e.1 with r|r|r|r <;> rw [r] at hz ⊢
      · exact onD u hx hz
      · exact onA u hx hz
      · exact onB u hx hz
      · exact onC u hx hz
    obtain ⟨t,ht,h⟩ := tr
    refine ⟨t,ht,?_⟩
    unfold Uses
    unfold Same at h he ⊢
    grind

end Lengths
end Avoid
