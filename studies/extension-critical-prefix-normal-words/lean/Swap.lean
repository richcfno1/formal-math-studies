import Average

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

def mix (s : Finset (Fin n)) (x y : Word n) : Word n := fun i => if i ∈ s then y i else x i

theorem swapped (s : Finset (Fin n)) :
    Function.Involutive (fun w : Word n × Word n => (mix s w.1 w.2,mix s w.2 w.1)) := by
  intro w
  ext i <;> simp [mix] <;> split <;> rfl

theorem avg_swap (s : Finset (Fin n)) (f : Word n → Word n → ℝ) :
    avg (fun x => avg (fun y => f (mix s x y) (mix s y x))) =
      avg (fun x => avg (fun y => f x y)) := by
  have e := Fintype.sum_equiv ((swapped s).toPerm _)
    (fun w : Word n × Word n => f (mix s w.1 w.2) (mix s w.2 w.1))
    (fun w => f w.1 w.2) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  unfold avg
  simp only [div_eq_mul_inv,← sum_mul,e]

theorem factor_avg (f g : Word n → ℝ) :
    avg (fun x => avg (fun y => f x * g y)) = avg f * avg g := by
  simp_rw [avg_mul]
  exact avg_right _ _

def Depends (s : Finset (Fin n)) (A : Word n → Prop) : Prop :=
  ∀ x y, (∀ j ∈ s, x j = y j) → (A x ↔ A y)

theorem independent {A B : Word n → Prop} {s t : Finset (Fin n)} (d : Disjoint s t)
    (f : Depends s A) (g : Depends t B) :
    prob (fun w => A w ∧ B w) = prob A * prob B := by
  unfold prob
  simp_rw [flag_and]
  rw [← factor_avg]
  rw [← avg_swap t (fun x y => flag (A x) * flag (B y))]
  apply avg_eq
  intro x
  rw [← avg_const (n := n) (flag (A x) * flag (B x))]
  apply avg_eq
  intro y
  have a := f (mix t x y) x (fun i hi => by simp [mix,disjoint_left.mp d hi])
  have b := g (mix t y x) x (fun i hi => by simp [mix,hi])
  rw [a,b]

def Corr (s : Finset (Fin n)) (A B : Word n → Prop) : ℝ :=
  avg fun x => avg fun y => flag (A x) * flag (B (mix s x y))

theorem corr_empty (A B : Word n → Prop) : Corr ∅ A B = prob (fun w => A w ∧ B w) := by
  have e (x y : Word n) : mix ∅ x y = x := by ext; simp [mix]
  simp [Corr,prob,flag_and,e]

theorem corr_full (A : Word n → Prop) {B : Word n → Prop}
    {s : Finset (Fin n)} (h : Depends s B) : Corr s A B = prob A * prob B := by
  unfold prob
  rw [← factor_avg]
  apply avg_eq
  intro x
  apply avg_eq
  intro y
  rw [h (mix s x y) y (fun i hi => by simp [mix,hi])]

end
end PN
