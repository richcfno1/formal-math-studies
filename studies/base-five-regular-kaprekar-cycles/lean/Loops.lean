import Slices

noncomputable section
namespace Kaprekar
open Finset


variable {α : Type} {f : α → α} {P : α → Prop} {x : α}
variable {u v : Triple} {i j : Index} {s m n : ℕ}

/-- The point itself belongs to a cycle, all of whose points satisfy P. -/
def Loop (f : α → α) (P : α → Prop) (x : α) :=
  (∃ q, 0 < q ∧ f^[q] x=x) ∧ ∀ k : ℕ, P (f^[k] x)

theorem Loop.now (h : Loop f P x) : P x := h.2 0

theorem Loop.shift (h : Loop f P x) (t : ℕ) : Loop f P (f^[t] x) := by
  obtain ⟨⟨q,hq,e⟩,p⟩ := h
  refine ⟨⟨q,hq,?_⟩,fun k => ?_⟩
  · rw [← Function.iterate_add_apply,add_comm,Function.iterate_add_apply,e]
  rw [← Function.iterate_add_apply]
  exact p _

theorem Loop.pred (h : Loop f P x) : ∃ y, Loop f P y ∧ f y=x := by
  obtain ⟨q,hq,e⟩ := h.1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [Function.iterate_succ_apply'] at e
  exact ⟨_,h.shift k,e⟩

theorem Loop.map {β : Type} {g : β → β} {Q : β → Prop} (h : Loop f P x)
    (d : α → β) (cond : ∀ y, Loop f P y → Q (d y))
    (step : ∀ y, Loop f P y → d (f y)=g (d y)) : Loop g Q (d x) := by
  have iter (k : ℕ) : g^[k] (d x)=d (f^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,step _ (h.shift _)]
  obtain ⟨q,hq,e⟩ := h.1
  refine ⟨⟨q,hq,by rw [iter,e]⟩,fun k => ?_⟩
  rw [iter]
  exact cond _ (h.shift _)

abbrev Reg := Loop F Index.regular

theorem stable (h : Reg i) : (F i).d0 = i.d0 := by
  have k (t : ℕ) : (F^[t+1] i).d0 ≤ (F i).d0 := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (certify (h.2 _)).1.trans ih
  obtain ⟨q,p,e⟩ := h.1
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact le_antisymm (certify h.now).1 (by simpa only [e] using k l)

theorem mirror (h : Reg i) : i.d1=i.d3 := by
  obtain ⟨j,g,rfl⟩ := h.pred
  exact ((certify g.now).2 (stable g) h.now).1

theorem cert_next (h : Reg i) : branch i.d1 i.d2 (i.d4-i.d0) (reduce (F i)) :=
  ((certify h.now).2 (stable h) (h.2 1)).2 (mirror h)

theorem branch_eq {a b c : ℕ} (h : branch a b c v) (p : 0<a) (q : 0<b) :
    v=move ⟨a,b,c⟩ := by
  unfold move
  rcases h with ⟨e0,e1,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,e1,e2,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,rfl⟩ <;>
    simp only <;> split_ifs <;> first | rfl | omega

def Active (u : Triple) :=
  0<u.a ∧ 0<u.b ∧ 0<u.c ∧ branch u.a u.b u.c (move u)

abbrev Circuit := Loop move Active

theorem reduce_move (h : Reg i) : reduce (F i) = move (reduce i) :=
  branch_eq (cert_next h) h.now.2.1 h.now.2.2.1

theorem reduced (h : Reg i) : Circuit (reduce i) := by
  apply h.map reduce _ (fun _ v => reduce_move v)
  intro j v
  have t := cert_next v
  rw [reduce_move v] at t
  obtain ⟨_,p,q,_,_,e⟩ := v.now
  exact ⟨p,q,Nat.sub_pos_of_lt e,t⟩

theorem repack (h : Reg i) : packed i.d0 1 (reduce i) = i := by
  have t := mirror h
  have e := h.now.2.2.2.2.2
  obtain ⟨s,a,b,d,c⟩ := i
  simp only at t e
  simp [packed,reduce,Nat.sub_add_cancel e.le,t]

end Kaprekar
