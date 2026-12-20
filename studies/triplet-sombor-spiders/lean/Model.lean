import Stability

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

def F (n D : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val+1 = j.val ∧ j.val ≤ n-D) ∨ (j.val+1 = i.val ∧ i.val ≤ n-D) ∨
    (i.val=0 ∧ n-D < j.val) ∨ (j.val=0 ∧ n-D < i.val)
  symm := ⟨by intros; omega⟩
  loopless := ⟨by intro; omega⟩

theorem F_one (n : ℕ) : F n 1 = pathGraph n := by
  ext i j
  rw [pathGraph_adj]
  simp only [F]
  omega

theorem degreeTree {V : Type} [Fintype V] {G : SimpleGraph V} (p : G.Connected)
    (d : (∑ x, G.degree x)+2=2*Fintype.card V) : G.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨p,?_⟩
  rw [G.sum_degrees_eq_twice_card_edges,edgeFinset_card] at d
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega


namespace Model

variable {n D : ℕ} {o x y : Fin n}

theorem centerNbr (h : D + 3 ≤ n) (a : o.val=0) :
    (F n D).Adj o x ↔ x.val=1 ∨ n-D < x.val := by
  simp only [F]
  omega

theorem reach (a : o.val=0) (x : Fin n) : (F n D).Reachable o x := by
  by_cases z : x.val=0
  · rw [show x=o by omega]
  by_cases t : x.val ≤ n-D
  · let y : Fin n := ⟨x.val-1,by omega⟩
    have e : (F n D).Adj y x := Or.inl ⟨by simp [y]; omega,t⟩
    exact (reach a y).trans e.reachable
  exact (show (F n D).Adj o x from Or.inr (Or.inr (Or.inl ⟨a,by omega⟩))).reachable
termination_by x.val
decreasing_by simp; omega

theorem centerD (d : 1 ≤ D) (h : D+3 ≤ n) (a : o.val=0) :
    (F n D).degree o=D := by
  rw [← card_neighborFinset_eq_degree]
  apply Eq.trans _ (card_range D)
  apply card_bij (fun x _ => x.val-(n-D))
  · intro x p
    rw [mem_neighborFinset,centerNbr h a] at p
    rw [mem_range]
    omega
  · intro x p y q e
    rw [mem_neighborFinset,centerNbr h a] at p q
    omega
  intro j p
  rw [mem_range] at p
  let i := if j=0 then 1 else j+(n-D)
  refine ⟨⟨i,by unfold i; split <;> omega⟩,?_,?_⟩
  · rw [mem_neighborFinset,centerNbr h a]
    simp only [i]
    split <;> omega
  simp only [i]
  split <;> omega

theorem otherD (d : 1 ≤ D) (b : x.val≠0) :
    (F n D).degree x = if x.val < n-D then 2 else 1 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases p : x.val < n-D
  · rw [ite_eq_left p]
    let y : Fin n := ⟨x.val-1,by omega⟩
    let z : Fin n := ⟨x.val+1,by omega⟩
    refine card_eq_two.mpr ⟨y,z,by simp [y,z],?_⟩
    ext v
    rw [mem_neighborFinset]
    simp only [mem_insert,mem_singleton,F,Fin.ext_iff,y,z]
    omega
  rw [ite_eq_right p]
  let y : Fin n := ⟨if x.val=n-D then x.val-1 else 0,by split <;> omega⟩
  refine card_eq_one.mpr ⟨y,?_⟩
  ext v
  rw [mem_neighborFinset]
  simp only [mem_singleton,F,Fin.ext_iff,y]
  split <;> omega

theorem modelTree (d : 1 ≤ D) (h : D+3 ≤ n) : (F n D).IsTree := by
  let o : Fin n := ⟨0,by omega⟩
  have a : o.val=0 := rfl
  have p : Nonempty (Fin n) := ⟨o⟩
  apply degreeTree ⟨fun x y => (reach a x).symm.trans (reach a y)⟩
  have g (v : Fin n) : (F n D).degree v = 1 + (if o=v then D-1 else 0) +
      (if 0 < v.val ∧ v.val < n-D then 1 else 0) := by
    by_cases e : o=v
    · subst v
      rw [centerD d h a,ite_eq_left rfl]
      split <;> omega
    rw [otherD d (by omega),ite_eq_right e]
    split <;> split <;> omega
  have k : (univ.filter (fun i : Fin n => 0 < i.val ∧ i.val < n-D)).card=n-D-1 := by
    apply Eq.trans _ (card_range _)
    apply card_bij (fun i _ => i.val-1)
    · simp; intros; omega
    · simp; intros; omega
    intro j p
    rw [mem_range] at p
    refine ⟨⟨j+1,by omega⟩,?_,by simp⟩
    simp; omega
  simp only [g,sum_add_distrib,Fintype.sum_ite_eq,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one,sum_boole,k,Nat.cast_id]
  omega

end Model

end
end Spider
