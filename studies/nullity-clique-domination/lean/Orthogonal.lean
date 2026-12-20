import Definition

namespace Nullity

open SimpleGraph
open scoped Classical

variable {V C I : Type} [Fintype C] [Fintype I] {G : SimpleGraph V}

structure Pattern (G : SimpleGraph V) (C I : Type) where
  c : C → V
  x : I → V
  y : I → V
  clique : ∀ i j, G.Adj (c i) (c j) ↔ i ≠ j
  stable : ∀ i j, ¬ G.Adj (x i) (x j)
  witness : ∀ i j, G.Adj (x i) (y j) ↔ i=j
  a : C
  b : C
  different : a ≠ b
  left : ∀ i, ¬G.Adj (c a) (x i)
  right : ∀ i, ¬G.Adj (c b) (x i)

theorem vanish (f : C → ℝ) (a b : C) (d : a ≠ b)
    (h : f a=∑ i, f i) (l : f b=∑ i, f i)
    (q : (∑ i, f i)^2 = ∑ i, (f i)^2) : ∀ i, f i=0 := by
  have w : ∑ i ∈ Finset.univ.erase a, (f i)^2=0 := by
    have t := Finset.sum_erase_add Finset.univ (fun i => (f i)^2) (Finset.mem_univ a)
    rw [h,← q] at t
    linarith
  have p (i : C) (e : i ≠ a) : f i=0 := by
    have z := Finset.single_le_sum (s:=Finset.univ.erase a)
      (f:=fun j => (f j)^2) (fun j _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)
    rw [w] at z
    nlinarith
  intro i
  by_cases e : i=a
  · rw [e,h,← l]
    exact p b d.symm
  exact p i e

namespace Pattern

variable (P : Pattern G C I)

def relation (f : C → ℝ) (g : I → ℝ) : Prop :=
  ∀ v, (∑ j, f j * matrix G v (P.c j)) + (∑ j, g j * matrix G v (P.x j)) = 0

variable {P} {f : C → ℝ} {g : I → ℝ} (z : P.relation f g)
include z

theorem atClique (i : C) :
    (∑ j, f j)-f i + (∑ j, g j * matrix G (P.c i) (P.x j)) = 0 := by
  have t := z (P.c i)
  have w : (∑ j, f j * matrix G (P.c i) (P.c j))=(∑ j, f j)-f i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ f (Finset.mem_univ i)]
    simp only [entry,P.clique,ne_eq,not_true_eq_false,ite_false,mul_zero,add_zero,add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro j m
    simp [(Finset.mem_erase.mp m).1.symm]
  rw [w] at t
  exact t

theorem atStable (i : I) : (∑ j, f j * matrix G (P.x i) (P.c j))=0 := by
  have t := z (P.x i)
  have u : (∑ j, g j * matrix G (P.x i) (P.x j))=0 := by simp [entry,P.stable]
  rwa [u,add_zero] at t

theorem square : (∑ i, f i)^2=∑ i, (f i)^2 := by
  have h : (∑ i, f i*(∑ j, g j*matrix G (P.c i) (P.x j)))=0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← mul_zero (g j),← atStable z j,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [sym G]
    ring
  have t (i : C) : ∑ j, g j*matrix G (P.c i) (P.x j) = f i - ∑ j, f j := by
    linarith [atClique z i]
  simp_rw [t,mul_sub,←sq] at h
  rw [Finset.sum_sub_distrib,←Finset.sum_mul] at h
  linarith

theorem first : ∀ i, f i=0 := by
  apply vanish f P.a P.b P.different _ _ (square z)
  · have t := atClique z P.a
    simp [entry,P.left] at t
    linarith
  have t := atClique z P.b
  simp [entry,P.right] at t
  linarith

theorem second (i : I) : g i=0 := by
  have t := z (P.y i)
  have w (j : I) : matrix G (P.y i) (P.x j) = if j=i then 1 else 0 := by
    rw [sym,entry,P.witness]
  simpa [w,first z] using t

end Pattern
end Nullity
