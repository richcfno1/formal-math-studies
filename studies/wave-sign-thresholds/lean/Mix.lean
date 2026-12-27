import Bracket
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace WaveGain
open Finset

open scoped Classical

variable {S : Type}

def Plus (x : S → ℝ) := ∃ j, 0 < x j
def Minus (x : S → ℝ) := ∃ j, x j < 0

def Cone (x : S → ℝ) (t : ℝ) :=
  (¬ Minus x → cmp (Plus x) 0 t) ∧ (¬ Plus x → cmp (Minus x) t 0)

variable [Fintype S] {x w : S → ℝ} {t : ℝ}

theorem cone_necessary (hw : ∀ j, 0 < w j) : Cone x (∑ j, w j * x j) := by
  constructor
  · intro h
    have hn (j : S) (_ : j ∈ univ) : 0 ≤ w j * x j :=
      mul_nonneg (hw j).le (le_of_not_gt fun h1 => h ⟨j,h1⟩)
    refine ⟨sum_nonneg hn, ?_⟩
    rintro ⟨j,hj⟩
    exact sum_pos' hn ⟨j,mem_univ _,mul_pos (hw j) hj⟩
  · intro h
    have hn (j : S) (_ : j ∈ univ) : w j * x j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hw j).le (le_of_not_gt fun h1 => h ⟨j,h1⟩)
    refine ⟨sum_nonpos hn, ?_⟩
    rintro ⟨j,hj⟩
    exact sum_neg' hn ⟨j,mem_univ _,mul_neg_of_pos_of_neg (hw j) hj⟩

theorem adjust (j : S) (hj : x j ≠ 0) (hd : 0 < (t-∑ i, x i)/x j) :
    ∃ w : S → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i*x i = t := by
  let d := (t-∑ i, x i)/x j
  refine ⟨fun i => 1 + if i = j then d else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact add_pos zero_lt_one hd
    · norm_num
  · simp only [add_mul, one_mul, ite_mul, zero_mul, sum_add_distrib]
    simp [d,div_mul_cancel₀ _ hj]

theorem cone_sufficient (h : Cone x t) :
    ∃ w : S → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i*x i = t := by
  have h0 : Cone x (∑ i, x i) := by
    simpa using cone_necessary (x := x) (w := fun _ => 1) (fun _ => zero_lt_one)
  have scale (hp : 0 < t/(∑ i, x i)) (hn : (∑ i, x i) ≠ 0) :
      ∃ w : S → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i*x i = t := by
    exact ⟨fun _ => t/(∑ i, x i), fun _ => hp, by rw [← mul_sum, div_mul_cancel₀ _ hn]⟩
  by_cases hp : Plus x <;> by_cases hm : Minus x
  · rcases lt_trichotomy (∑ i, x i) t with hlt|he|hgt
    · obtain ⟨j,hj⟩ := hp
      exact adjust j hj.ne' (div_pos (sub_pos.mpr hlt) hj)
    · exact ⟨fun _ => 1,fun _ => zero_lt_one,by simpa using he⟩
    · obtain ⟨j,hj⟩ := hm
      exact adjust j hj.ne (div_pos_of_neg_of_neg (sub_neg.mpr hgt) hj)
  · have hs := (h0.1 hm).2 hp
    exact scale (div_pos ((h.1 hm).2 hp) hs) hs.ne'
  · have hs := (h0.2 hp).2 hm
    exact scale (div_pos_of_neg_of_neg ((h.2 hp).2 hm) hs) hs.ne
  · have e := le_antisymm (h.2 hp).1 (h.1 hm).1
    have e0 := le_antisymm (h0.2 hp).1 (h0.1 hm).1
    exact ⟨fun _ => 1, fun _ => zero_lt_one, by simp [e0,e]⟩

end WaveGain
