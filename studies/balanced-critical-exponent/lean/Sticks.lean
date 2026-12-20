import Blocks

namespace Balance

open Finset
open scoped Classical
noncomputable section

/-- Consequences of the absence of a factor of exponent at least (d−1)/(d−2). -/
structure Sparse {d : ℕ} (w : Word d) : Prop where
  big : 5 ≤ d
  spaced : ∀ i j, w i = w j → i+d-1 ≤ j ∨ j+d-1 ≤ i ∨ i=j
  pair : ∀ i p, 0 < p → p ≤ d+1 → w i = w (i+p) → w (i+1) ≠ w (i+p+1)

namespace Sparse
variable {d : ℕ} {w : Word d}

theorem of_not {w : Word d} (hd : 5 ≤ d)
    (bad : ¬∃ i p r, 0 < p ∧ Match w i p r ∧ p ≤ (d-2)*r) : Sparse w := by
  refine ⟨hd,?_,?_⟩
  · have z (i j : ℕ) (e : w i = w j) (lt : i < j) : i+d-1 ≤ j := by
      by_contra! f
      apply bad
      refine ⟨i,j-i,1,by omega,?_,by omega⟩
      intro s hs
      rw [show s=0 by omega,Nat.add_zero,Nat.add_zero,Nat.add_sub_of_le lt.le]
      exact e
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact Or.inl (z i j e l)
    · exact Or.inr (Or.inr l)
    · exact Or.inr (Or.inl (z j i e.symm l))
  intro i p hp pd e f
  apply bad
  refine ⟨i,p,2,hp,?_,by omega⟩
  intro j hj
  interval_cases j
  · exact e
  · exact f

theorem adj (h : Sparse w) (i : ℕ) : w (i+1) ≠ w i := by
  intro e
  have := h.spaced _ _ e
  have := h.big
  omega

theorem full (h : Sparse w) (x : Fin d) (i : ℕ) : 0 < num w x i (d+1) := by
  have big := h.big
  have free : ∃ y, y ≤ d ∧ ∀ j < d-1, w (i+y) ≠ w (i+j) := by
    by_cases e : w i = w (i+(d-1))
    · refine ⟨d,le_rfl,?_⟩
      intro j hj z
      have := h.spaced _ _ z
      have jl : j ≤ 1 := by omega
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · have := h.spaced _ _ (z.trans e)
        omega
      · have t := h.pair i (d-1) (by omega) (by omega) e
        rw [show i+(d-1)+1=i+d by omega] at t
        exact t z.symm
    · refine ⟨d-1,by omega,?_⟩
      intro j hj z
      have := h.spaced _ _ z
      rw [show j=0 by omega] at z
      exact e z.symm
  obtain ⟨y,hy,f⟩ := free
  let select (j : Fin d) := if j.val < d-1 then w (i+j.val) else w (i+y)
  have inj : Function.Injective select := by
    intro a b e
    apply Fin.ext
    unfold select at e
    split at e <;> split at e
    · have := h.spaced _ _ e
      omega
    · exact (f _ (by assumption) e.symm).elim
    · exact (f _ (by assumption) e).elim
    · omega
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj x
  rw [num_hit]
  unfold select at ha
  split at ha
  · exact ⟨a.val,by omega,ha⟩
  · exact ⟨y,by omega,ha⟩

theorem next (h : Sparse w) (i : ℕ) :
    ∃ p, d-1 ≤ p ∧ p ≤ d+1 ∧ w i = w (i+p) := by
  obtain ⟨j,hj,z⟩ := (num_hit _ _ _ _).mp (h.full (w i) (i+1))
  have := h.spaced _ _ z
  have := h.big
  refine ⟨1+j,by omega,by omega,?_⟩
  rw [← Nat.add_assoc]
  exact z.symm

end Sparse

/-- The return length e is one of d−1,d,d+1. A balanced word disallows
both extremes on the same letter. -/
structure Sticks {d : ℕ} (w : Word d) (e : ℕ → ℕ) extends Sparse w where
  gaps : ∀ i, d-1 ≤ e i ∧ e i ≤ d+1
  returnEq : ∀ i, w i = w (i+e i)
  opposite : ∀ i j, w i = w j → e i = d-1 → e j ≠ d+1

theorem build_sticks {d : ℕ} {w : Word d} (h : Sparse w) (bal : Balanced w) :
    ∃ e, Sticks w e := by
  let e i := Classical.choose (h.next i)
  have data (i : ℕ) : d-1 ≤ e i ∧ e i ≤ d+1 ∧ w i = w (i+e i) :=
    Classical.choose_spec (h.next i)
  have big := h.big
  refine ⟨e,h,fun i => ⟨(data i).1,(data i).2.1⟩,fun i => (data i).2.2,?_⟩
  intro i j same short long
  have two : 2 ≤ num w (w i) i d := by
    have first : 0 < num w (w i) i (d-1) :=
      (num_hit _ _ _ _).mpr ⟨0,by omega,rfl⟩
    have hit := (data i).2.2
    rw [short] at hit
    have : num w (w i) i ((d-1)+1) = num w (w i) i (d-1)+1 := by
      rw [num,ite_eq_left hit.symm]
    rw [Nat.sub_add_cancel (by omega)] at this
    omega
  have zero : num w (w i) (j+1) d = 0 := by
    by_contra! bad
    obtain ⟨k,hk,t⟩ := (num_hit _ _ _ _).mp (show 0 < num w (w i) (j+1) d by omega)
    have u := (data j).2.2
    rw [long] at u
    have := h.spaced _ _ (t.trans same)
    have := h.spaced _ _ ((t.trans same).trans u)
    omega
  have := bal (w i) i (j+1) d
  omega

end
end Balance
