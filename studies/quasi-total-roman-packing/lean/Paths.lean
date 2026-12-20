import Formula

namespace Roman
open Finset
open scoped Classical
noncomputable section

variable {n m : ℕ}

def path (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x.val+1=y.val ∨ y.val+1=x.val
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun x e => by omega⟩

theorem pathIso (h : 2 ≤ n) : NoIso (path n) := by
  intro x
  by_cases e : x.val=0
  · exact ⟨⟨1,by omega⟩,Or.inl (by simp [e])⟩
  exact ⟨⟨x.val-1,by omega⟩,Or.inr (by simp; omega)⟩

theorem pathConn (h : 2 ≤ n) : (path n).Connected := by
  let z : Fin n := ⟨0,by omega⟩
  have step (i : ℕ) (l : i < n) : (path n).Reachable z ⟨i,l⟩ := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      have a : (path n).Adj ⟨i,by omega⟩ ⟨i+1,l⟩ := Or.inl rfl
      exact (ih _).trans a.reachable
  let N : Nonempty (Fin n) := ⟨z⟩
  exact ⟨fun x y => (step _ x.isLt).symm.trans (step _ y.isLt)⟩

theorem atLeast (h : 2 ≤ n) : n ≤ 2*total (path n) := by
  obtain ⟨D,t,c⟩ := getTot (pathIso h)
  choose f a b using t
  let g (v : Fin n) := (f v,decide (v.val < (f v).val))
  have e : #(univ : Finset (Fin n)) ≤ #(D ×ˢ (univ : Finset Bool)) := by
    apply card_le_card_of_injOn g
    · exact fun u _ => mem_product.mpr ⟨a u,mem_univ _⟩
    intro u _ v _ r
    simp only [g,Prod.mk.injEq,decide_eq_decide] at r
    have d := b u
    have l := b v
    simp only [path] at d l
    omega
  simpa [card_product,c,mul_comm] using e

def selected (p : Fin m × Bool) : Fin (4*m) := ⟨4*p.1.val+1+p.2.toNat,by
  obtain ⟨a,b⟩ := p
  cases b <;> simp <;> omega⟩

theorem atMost (m : ℕ) : total (path (4*m)) ≤ 2*m := by
  let D := univ.image (selected (m:=m))
  have a : Tot (path (4*m)) D := by
    intro v
    let j : Fin m := ⟨v.val/4,by omega⟩
    let b := decide (v.val%4=1 ∨ v.val%4=3)
    refine ⟨selected (j,b),mem_image_of_mem _ (mem_univ _),?_⟩
    by_cases e : v.val%4=1 ∨ v.val%4=3
    · rw [show b=true from decide_eq_true e]
      simp [path,selected,j]
      omega
    rw [show b=false from decide_eq_false e]
    simp [path,selected,j]
    omega
  have c : total (path (4*m)) ≤ #D := min_le a
  exact c.trans (card_image_le.trans (by simp [mul_comm]))

theorem pathTotal (h : 1 ≤ m) : total (path (4*m))=2*m := by
  have := atMost m
  have := atLeast (n:=4*m) (by omega)
  omega

end
end Roman
