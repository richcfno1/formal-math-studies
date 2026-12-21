import Products
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Boxes of labeled families and their frequencies -/

namespace StrictMajority
open Finset
open scoped Classical

variable {I J L : Type} [Fintype I] [Fintype J] [DecidableEq J]

def box (A : L → Family I) (b : J → L) : Family (J × I) :=
  (Fintype.piFinset fun t => A (b t)).image Function.uncurry

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem uncurry_box_inj :
    Function.Injective (Function.uncurry : (J → I → Bool) → J × I → Bool) :=
  fun _ _ e => funext fun i => funext fun j => congrFun e (i,j)

theorem box_mem (A : L → Family I) (b : J → L) (x : J × I → Bool) :
    x ∈ box A b ↔ ∀ j, (fun i => x (j,i)) ∈ A (b j) := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact Fintype.mem_piFinset.mp hf
  · exact fun h => mem_image.mpr ⟨_,Fintype.mem_piFinset.mpr h, rfl⟩

theorem box_card (A : L → Family I) (b : J → L) :
    (box A b).card = ∏ j, (A (b j)).card := by
  rw [box, card_image_of_injective _ uncurry_box_inj, Fintype.card_piFinset]

theorem box_freq (A : L → Family I) (b : J → L) (t : J) (i : I) :
    freq (box A b) (t,i) * (A (b t)).card =
      freq (A (b t)) i * (box A b).card := by
  let f : J → Family I := fun j =>
    if j = t then (A (b j)).filter (fun x => x i = true) else A (b j)
  have he : ((Fintype.piFinset fun j => A (b j)).filter fun x => x t i = true) =
      Fintype.piFinset f := by
    ext x
    rw [mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hx, hi⟩ j
      by_cases hj : j = t
      · subst j; simp [f, hx, hi]
      · simp [f, hj, hx]
    · intro h
      have ht := h t
      simp only [f, ite_true, mem_filter] at ht
      refine ⟨fun j => ?_, ht.2⟩
      by_cases hj : j = t
      · subst j; exact ht.1
      · simpa [f, hj] using h j
  rw [box_card, freq, box, filter_image, card_image_of_injective _ uncurry_box_inj]
  change ((Fintype.piFinset fun j => A (b j)).filter fun x => x t i = true).card * _ = _
  rw [he, Fintype.card_piFinset, ← prod_erase_mul _ _ (mem_univ t),
    ← prod_erase_mul univ (fun j => (A (b j)).card) (mem_univ t)]
  have hh : (∏ j ∈ univ.erase t, (f j).card) =
      ∏ j ∈ univ.erase t, (A (b j)).card :=
    prod_congr rfl fun j hj => by simp [f, (mem_erase.mp hj).1]
  rw [hh, show (f t).card = freq (A (b t)) i by simp [freq,f]]
  ring


noncomputable def mass (B : Family I) (i : I) : ℝ := (freq B i : ℝ) / B.card

noncomputable def sizeLog (B : Family I) : ℝ := Real.log B.card

theorem box_positive (A : L → Family I) (hA : ∀ l, 0 < (A l).card) (b : J → L) :
    0 < (box A b).card := by
  rw [box_card]
  exact prod_pos fun _ _ => hA _

theorem box_log (A : L → Family I) (hA : ∀ l, 0 < (A l).card) (b : J → L) :
    sizeLog (box A b) = ∑ j, sizeLog (A (b j)) := by
  rw [sizeLog, box_card, Nat.cast_prod]
  exact Real.log_prod fun j _ => Nat.cast_ne_zero.mpr (hA _).ne'

theorem box_mass (A : L → Family I) (hA : ∀ l, 0 < (A l).card)
    (b : J → L) (t : J) (i : I) : mass (box A b) (t,i) = mass (A (b t)) i := by
  rw [mass, mass, div_eq_div_iff (Nat.cast_ne_zero.mpr (box_positive A hA b).ne')
    (Nat.cast_ne_zero.mpr (hA _).ne')]
  exact_mod_cast box_freq A b t i

omit [DecidableEq J] in
theorem Bound.mix [DecidableEq I] (h : Bound 1 2)
    (P : Finset (Family I)) (B : J → Family I) (N : ℕ)
    (hp : Compatible P) (hu : ∃ A ∈ P, ∃ x ∈ A, ∃ i, x i = true)
    (hs : ∀ A ∈ P, A.card ≤ N+1)
    (he : big P N = univ.image B)
    (hc : ∀ j, (B j).card = N+1) (hinj : Function.Injective B) :
    ∃ i, (Fintype.card J : ℝ) ≤ 2 * ∑ j, mass (B j) i := by
  obtain ⟨i,hi⟩ := h.transfer hp hu hs
  rw [he, card_image_of_injective _ hinj, card_univ, sum_image hinj.injOn, one_mul] at hi
  refine ⟨i,?_⟩
  simp only [mass, hc, div_eq_mul_inv, ← sum_mul, ← mul_assoc]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact_mod_cast hi

end StrictMajority
