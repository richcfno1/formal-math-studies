import Swap

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

def Step (j : Fin n) (x y : Word n) : Prop :=
  (∀ i, i ≠ j → x i = y i) ∧ digit (x j) ≤ digit (y j)

def Down (s : Finset (Fin n)) (A : Word n → Prop) : Prop :=
  ∀ j ∈ s, ∀ x y, Step j x y → A y → A x

def Up (s : Finset (Fin n)) (A : Word n → Prop) : Prop :=
  ∀ j ∈ s, ∀ x y, Step j x y → A x → A y

theorem flag_mono {a b : Prop} (h : a → b) : flag a ≤ flag b := by
  by_cases ha : a
  · rw [flag_true ha,flag_true (h ha)]
  rw [flag_false ha]
  exact flag_nonneg _

theorem resample {s t : Finset (Fin n)} {j : Fin n} (hj : j ∉ t) (hs : j ∈ s)
    {A B : Word n → Prop} (f : Down s A) (g : Up s B) (x y : Word n) :
    flag (A x) * flag (B (mix t x y)) +
      flag (A (mix {j} x y)) * flag (B (mix t (mix {j} x y) (mix {j} y x))) ≤
    flag (A x) * flag (B (mix (insert j t) x y)) +
      flag (A (mix {j} x y)) * flag (B (mix (insert j t) (mix {j} x y) (mix {j} y x))) := by
  have h0 : mix t (mix {j} x y) (mix {j} y x) = mix (insert j t) x y := by
    ext i
    by_cases hi : i = j
    · subst i; simp [mix,hj]
    simp [mix,hi]
  have h1 : mix (insert j t) (mix {j} x y) (mix {j} y x) = mix t x y := by
    ext i
    by_cases hi : i = j
    · subst i; simp [mix,hj]
    simp [mix,hi]
  rw [h0,h1]
  rcases le_total (digit (x j)) (digit (y j)) with h|h
  · have v := flag_mono (f j hs x (mix {j} x y)
      ⟨fun i hi => by simp [mix,hi],by simpa [mix]⟩)
    have w := flag_mono (g j hs (mix t x y) (mix (insert j t) x y)
      ⟨fun i hi => by simp [mix,hi],by simpa [mix,hj]⟩)
    nlinarith [mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr w)]
  · have v := flag_mono (f j hs (mix {j} x y) x
      ⟨fun i hi => by simp [mix,hi],by simpa [mix]⟩)
    have w := flag_mono (g j hs (mix (insert j t) x y) (mix t x y)
      ⟨fun i hi => by simp [mix,hi],by simpa [mix,hj]⟩)
    nlinarith [mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr w)]

theorem corr_double (j : Fin n) (s : Finset (Fin n)) (A B : Word n → Prop) :
    avg (fun x => avg (fun y => flag (A x) * flag (B (mix s x y)) +
      flag (A (mix {j} x y)) * flag (B (mix s (mix {j} x y) (mix {j} y x))))) =
    Corr s A B + Corr s A B := by
  simp_rw [avg_add]
  rw [avg_swap {j} (fun x y => flag (A x) * flag (B (mix s x y)))]
  rfl

theorem harris {s : Finset (Fin n)} {A B : Word n → Prop} (f : Down s A)
    (g : Up s B) (d : Depends s B) :
    prob (fun w => A w ∧ B w) ≤ prob A * prob B := by
  rw [← corr_full A d,← corr_empty]
  suffices ∀ t ⊆ s, Corr ∅ A B ≤ Corr t A B from this s (Subset.refl _)
  intro t
  induction t using Finset.induction_on with
  | empty => intro; exact le_rfl
  | @insert j t hj ih =>
    intro sub
    refine le_trans (ih (Subset.trans (subset_insert j t) sub)) ?_
    have k := sub (mem_insert_self j t)
    have h := avg_le fun x => avg_le fun y => resample hj k f g x y
    rw [corr_double,corr_double] at h
    exact le_of_add_le_add_left (by linarith : (0 : ℝ) + _ ≤ 0 + _)

end
end PN
