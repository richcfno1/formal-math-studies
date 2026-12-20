import Triples

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {x y z : V}

theorem firstStep (h : G.Reachable x y) (q : x ≠ y) : ∃ v, G.Adj x v := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact (q rfl).elim
  | cons a _ => exact ⟨_,a⟩

theorem fromHub (S : Finset V) (x : V) (h : x ∈ S) (adj : ∀ y ∈ S, y ≠ x → G.Adj x y) :
    (G.induce (S : Set V)).Connected := by
  let c : (S : Set V) := ⟨x,h⟩
  have : Nonempty (S : Set V) := ⟨c⟩
  have join (v : (S : Set V)) : (G.induce (S : Set V)).Reachable c v := by
    by_cases a : v.val=x
    · have q : c=v := Subtype.ext a.symm
      rw [q]
    exact (induce_adj.mpr (adj v.val v.property a)).reachable
  exact ⟨fun a b => (join a).symm.trans (join b)⟩

theorem within (S : Finset V) (h : (G.induce (S : Set V)).Connected)
    (a : x ∈ S) (b : y ∈ S) (j : x ≠ y) : ∃ z ∈ S, G.Adj x z := by
  let u : (S : Set V) := ⟨x,a⟩
  let v : (S : Set V) := ⟨y,b⟩
  obtain ⟨z,t⟩ := firstStep (h.preconnected u v) (fun k => j (congrArg Subtype.val k))
  exact ⟨_,z.property,induce_adj.mp t⟩

theorem hub {S : Finset V} (q : S.card=3) (h : (G.induce (S : Set V)).Connected) :
    ∃ x ∈ S, ∀ y ∈ S, y ≠ x → G.Adj x y := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp q
  let S : Finset V := {a,b,c}
  have ax : a ∈ S := by simp [S]
  have bx : b ∈ S := by simp [S]
  have cx : c ∈ S := by simp [S]
  have na := within S h ax bx ab
  have nb := within S h bx cx bc
  have nc := within S h cx ax ac.symm
  simp [S] at na nb nc
  by_cases u : G.Adj a b
  · by_cases v : G.Adj a c
    · exact ⟨a,ax,by simp [ab.symm,ac.symm,u,v]⟩
    have p := nc.resolve_left (fun e => v e.symm)
    exact ⟨b,bx,by simp [ab,bc.symm,u.symm,p.symm]⟩
  have p := na.resolve_left u
  have t := nb.resolve_left (fun e => u e.symm)
  exact ⟨c,cx,by simp [ac,bc,p.symm,t.symm]⟩

end
end Spider
