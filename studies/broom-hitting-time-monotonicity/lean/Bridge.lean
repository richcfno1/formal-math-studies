import Flow

/-! The exact hitting times affected by promotion of the selected leaf. -/
namespace Broom
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]
variable {W : Type} [Fintype W] {G : Graph V} {o x y : V} {b : Bool}

def R (G : Graph V) (W : Type) [Fintype W] := mass G + 2*amp W + 1

@[simp] theorem K_self (G : Graph V) (o : V) (b : Bool) (t : Join V W) :
    K G o W b t t = 0 := self _ _

theorem outbound_D (h : Connected G) (o : V) (W : Type) [Fintype W] (b : Bool) :
    K G o W b (C o) D = (if b then mass G+1 else R G W) := by
  have u := outside (t:=(D : Join V W)) h (fun _ => by simp [C,D]) b o
  cases b
  · have l (i : W) := leaf (o:=o) (b:=false) h i (show L i ≠ (D : Join V W) by simp [L,D])
    simp at l
    simp [l] at u
    simp only [R,amp,↓reduceIte,Bool.false_eq_true]
    linarith
  · simp at u ⊢; linarith

theorem payment (h : Connected G) (o : V) (j : W) (b : Bool) :
    let p : Join V W := if b then D else C o
    (∑ i : W, (K G o W b p (L j)-K G o W b (L i) (L j)-1)) =
      K G o W b p (L j)+1-2*amp W := by
  intro p
  have term (i : W) :
      K G o W b p (L j)-K G o W b (L i) (L j)-1 =
        (if i=j then K G o W b p (L j)+1 else 0)-2 := by
    by_cases s : i=j
    · subst i; simp; ring
    have l := leaf (o:=o) (b:=b) h i (show L i ≠ (L j : Join V W) by simpa [L])
    simp only [s,↓reduceIte,l]
    unfold p; cases b <;> simp <;> ring
  simp_rw [term]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
  simp [amp,mul_comm]

theorem outbound_L (h : Connected G) (o : V) (j : W) :
    K G o W false (C o) (L j) = R G W ∧
    K G o W true D (L j) = R G W ∧
    K G o W true (C o) (L j) = R G W + (mass G+1) := by
  have q (b) := outside (t:=(L j : Join V W)) h (fun _ => by simp [C,L]) b o
  have r (b) := pivot (o:=o) (b:=b) h (show D ≠ (L j : Join V W) by simp [D,L])
  have q₀ := q false
  have q₁ := q true
  have r₀ := r false
  have r₁ := r true
  have f := payment h o j false
  have t := payment h o j true
  simp only [↓reduceIte,Bool.false_eq_true,Bool.true_eq_false] at q₀ q₁ r₀ r₁ f t
  rw [f] at q₀
  rw [t] at r₁
  unfold R
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem towards_D (h : Connected G) (o x : V) (W : Type) [Fintype W] (b : Bool) :
    K G o W b (C x) D = H G x o + (if b then mass G+1 else R G W) := by
  rw [via_root h (fun _ => by simp [C,D]),outbound_D h]

theorem towards_L (h : Connected G) (o x : V) (j : W) (b : Bool) :
    K G o W b (C x) (L j) = H G x o + R G W + (if b then mass G+1 else 0) := by
  rw [via_root h (fun _ => by simp [C,L])]
  cases b
  · rw [(outbound_L h o j).1]; simp
  · rw [(outbound_L h o j).2.2]; simp [add_assoc]

theorem from_L (h : Connected G) (o x : V) (j : W) (b : Bool) :
    K G o W b (L j) (C x) = K G o W false (C o) (C x)+1+(if b then 2*amp W+1 else 0) := by
  rw [leaf h j (by simp [C,L])]
  cases b
  · simp; ring
  · simp only [↓reduceIte,inward h,unchanged h]; ring

theorem leaves (h : Connected G) (o : V) (i j : W) (b : Bool) :
    K G o W b (L i) (L j) = (if i=j then 0 else 1+R G W) := by
  by_cases a : i=j
  · subst i; simp
  rw [leaf h i (by simpa [L])]
  cases b <;> simp [a,(outbound_L h o j).1,(outbound_L h o j).2.1]

end
end Broom
