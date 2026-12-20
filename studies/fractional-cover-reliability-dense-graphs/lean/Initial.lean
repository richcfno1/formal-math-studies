import Uniform

namespace FRel

open SimpleGraph
open scoped Classical
noncomputable section

variable {n m t : ℕ} {G : SimpleGraph (Fin n)}

theorem lastThree (h : 3 ≤ n) (f : First G) (z : 3 ≤ Gᶜ.edgeFinset.card) :
    Triple G := by
  let a : Fin n := ⟨n-3,by omega⟩
  let b : Fin n := ⟨n-2,by omega⟩
  let c : Fin n := ⟨n-1,by omega⟩
  have A : a.val=n-3 := rfl
  have B : b.val=n-2 := rfl
  have C : c.val=n-1 := rfl
  have ab : a < b := by omega
  have bc : b < c := by omega
  have ac := ab.trans bc
  have d : ¬ G.Adj a b := by
    intro e
    let S : Finset (Sym2 (Fin n)) := {s(a,c),s(b,c)}
    have t (x y : Fin n) (u : x < y) (q : Gᶜ.Adj x y) : s(x,y) ∈ S := by
      have l := (compl_adj _ _ _).mp q
      have v : ¬ (x < a ∨ (x=a ∧ y<b)) := fun w => l.2 (f x y a b u ab w e)
      have k : ¬ (x=a ∧ y=b) := by rintro ⟨rfl,rfl⟩; exact l.2 e
      have j : (x=a ∨ x=b) ∧ y=c := by omega
      rcases j with ⟨rfl|rfl,rfl⟩ <;> simp [S]
    have p : Gᶜ.edgeFinset ⊆ S := by
      rintro ⟨⟨x,y⟩⟩ r
      have u : Gᶜ.Adj x y := by simpa using r
      rcases u.ne.lt_or_gt with k|k
      · exact t x y k u
      change s(x,y) ∈ S
      rw [Sym2.eq_swap]
      exact t y x k u.symm
    have pc := Finset.card_le_card p
    have sc : S.card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    omega
  refine ⟨a,b,c,?_,?_,?_⟩ <;> rw [compl_adj]
  · exact ⟨ab.ne,d⟩
  · exact ⟨ac.ne,fun e => d (f a b a c ab ac (Or.inr ⟨rfl,bc⟩) e)⟩
  exact ⟨bc.ne,fun e => d (f a b b c ab bc (Or.inl ab) e)⟩

theorem lexLoses (l : 3 ≤ t) (u : t+2 ≤ n) (f : First G)
    (h : Class G (size n t)) {e : ℝ} (p : Small n e) :
    ∃ H : SimpleGraph (Fin n), Class H (size n t) ∧ prob G e (1/2) < prob H e (1/2) := by
  have k := complement G
  rw [Fintype.card_fin,h.2] at k
  have t0 : t ≤ n.choose 2 := by
    have b := (admissible l u).1
    unfold size at b
    omega
  unfold size at k
  have t1 : 3 ≤ Gᶜ.edgeFinset.card := by
    have u : 3 ≤ n.choose 2 - (n.choose 2 - t) := by omega
    nth_rw 1 [← k] at u
    simp only [Nat.add_sub_cancel_left] at u
    convert u using 3
  have d : Triple G := lastThree (by omega) f t1
  have b : t+2 ≤ Fintype.card (Fin n) := by simpa
  obtain ⟨H,x,j,c⟩ := (centers l b).1
  rw [Fintype.card_fin] at j
  exact ⟨H,j,winsAtFirst (h.2.trans j.2.symm) c (clash d) (by simpa)⟩

end
end FRel
