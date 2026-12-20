import Graft

/-! Compare Dirichlet data for the two attachment patterns. -/
namespace Broom
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]
variable {W : Type} [Fintype W] {G : Graph V} {o x y : V} {b : Bool}

def K (G : Graph V) (o : V) (W : Type) [Fintype W] (b : Bool) := H (graft G o W b)

def amp (W : Type) [Fintype W] : ℝ := Fintype.card W

theorem current (h : Connected G) (ne : x ≠ y) :
    (∑ z ∈ G.N x, (H G x y-H G z y-1)) = 0 := by
  have t := first_step h ne
  unfold lap at t
  rw [sum_sub_distrib,t,sum_const,nsmul_eq_mul,mul_one,deg,sub_self]

variable {t : Join V W}

theorem leaf (h : Connected G) (i : W) (ne : L i ≠ t) :
    K G o W b (L i) t = 1+(if b then K G o W b D t else K G o W b (C o) t) := by
  have u := current (graft_connected h o W b) ne
  rw [graft_leaf] at u
  unfold K
  cases b <;> simp at u ⊢ <;> linarith

theorem pivot (h : Connected G) (ne : D ≠ t) :
    K G o W b D t - K G o W b (C o) t - 1 +
      (if b then ∑ i, (K G o W b D t-K G o W b (L i) t-1) else 0) = 0 := by
  have u := current (graft_connected h o W b) ne
  rw [graft_pivot] at u
  exact u

theorem core (h : Connected G) (ne : C x ≠ t) :
    lap G (fun z => K G o W b (C z) t) x - deg G x +
      (if x=o then K G o W b (C x) t - K G o W b D t -1 else 0) +
      (if b=false ∧ x=o then ∑ i, (K G o W b (C x) t-K G o W b (L i) t-1) else 0) = 0 := by
  have u := current (graft_connected h o W b) ne
  rw [graft_core,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at u
  exact u

theorem via_root (h : Connected G) (out : ∀ z, C z ≠ t) (x : V) (b : Bool) (o : V) :
    K G o W b (C x) t = H G x o + K G o W b (C o) t := by
  have z (u : V) (a : u ≠ o) :
      lap G (fun v => K G o W b (C v) t) u = lap G (fun v => H G v o) u := by
    have r := core (o:=o) (b:=b) h (out u)
    rw [first_step h a]
    simpa [a,sub_eq_zero] using r
  simpa using shift h z x

theorem outside (h : Connected G) (out : ∀ z, C z ≠ t) (b : Bool) (o : V) :
    (K G o W b (C o) t-K G o W b D t-1) +
      (if b=false then ∑ i, (K G o W b (C o) t-K G o W b (L i) t-1) else 0) = mass G := by
  have z (u : V) (a : u ≠ o) : lap G (fun v => K G o W b (C v) t) u = deg G u := by
    have r := core (o:=o) (b:=b) h (out u)
    simpa [a,sub_eq_zero] using r
  have r := core (o:=o) (b:=b) h (out o)
  rw [at_root z] at r
  simp only [↓reduceIte,and_true] at r
  linarith

theorem inward (h : Connected G) (o y : V) (W : Type) [Fintype W] (b : Bool) :
    K G o W b D (C y) = K G o W b (C o) (C y) + 1 + (if b then 2*amp W else 0) := by
  have r := pivot (o:=o) (b:=b) h (show (D : Join V W) ≠ C y by simp [D,C])
  cases b
  · simp at r ⊢; linarith
  · have u (i : W) := leaf (o:=o) (b:=true) h i (show L i ≠ C y by simp [L,C])
    simp only [↓reduceIte] at u r ⊢
    simp_rw [u,show ∀ a : ℝ, a-(1+a)-1 = -2 by intro;ring] at r
    rw [sum_const,nsmul_eq_mul,card_univ] at r
    unfold amp; linarith

theorem core_lap (h : Connected G) (o : V) (W : Type) [Fintype W] (b : Bool)
    (ne : x ≠ y) :
    lap G (fun v => K G o W b (C v) (C y)) x =
      deg G x + (if x=o then 2*amp W+2 else 0) := by
  have t := core (o:=o) (b:=b) h (show (C x : Join V W) ≠ C y by simpa [C])
  by_cases z : x=o
  · subst x
    rw [inward h] at t
    cases b
    · have u (i : W) := leaf (o:=o) (b:=false) h i (show L i ≠ C y by simp [L,C])
      simp at u t ⊢
      simp [u] at t
      unfold amp; linarith
    · simp at t ⊢; linarith
  · simpa [z,sub_eq_zero] using t

theorem unchanged (h : Connected G) (o x y : V) (W : Type) [Fintype W] :
    K G o W true (C x) (C y) = K G o W false (C x) (C y) := by
  have t (u : V) (a : u ≠ y) :=
    (core_lap h o W true a).trans (core_lap h o W false a).symm
  simpa [K] using shift h t x

end
end Broom
