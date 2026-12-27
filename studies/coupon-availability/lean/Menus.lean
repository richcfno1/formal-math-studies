import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A finite random offer and the exact cost of relabelling a menu maximum. -/

namespace Coupons
open Finset
noncomputable section

/-- Different outcomes may give the same menu. Each step uses a fresh outcome. -/
structure Law (α Ω : Type) [Fintype Ω] where
  menu : Ω → Finset α
  available : ∀ w, (menu w).Nonempty
  prob : Ω → ℝ
  nonneg : ∀ w, 0 ≤ prob w
  total : ∑ w, prob w = 1

variable {α Ω : Type} [Fintype Ω] (L : Law α Ω)

def mean (f : Ω → ℝ) : ℝ := ∑ w, L.prob w * f w

theorem mean_const (r : ℝ) : mean L (fun _ => r) = r := by
  rw [mean, ← sum_mul, L.total, one_mul]

theorem mean_add (f g : Ω → ℝ) :
    mean L (fun w => f w + g w) = mean L f + mean L g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_scale (r : ℝ) (f : Ω → ℝ) :
    mean L (fun w => r * f w) = r * mean L f := by
  simp only [mean, mul_left_comm (L.prob _) r, mul_sum]

theorem mean_mono {f g : Ω → ℝ} (hf : ∀ w, 0 < L.prob w → f w ≤ g w) :
    mean L f ≤ mean L g := by
  apply sum_le_sum
  intro w _
  rcases (L.nonneg w).eq_or_lt with h | h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left (hf w h) h.le

theorem mean_shift {f g : Ω → ℝ} (b : ℝ) (h : ∀ w, 0 < L.prob w → f w ≤ g w + b) :
    mean L f ≤ mean L g + b := by
  have t := mean_mono L (g := fun w => g w + b) h
  rwa [mean_add, mean_const] at t

def Linked (i j : α) := ∃ w, 0 < L.prob w ∧ i ∈ L.menu w ∧ j ∈ L.menu w

def pickMax (f : α → ℝ) (w : Ω) : α :=
  Classical.choose (exists_max_image (L.menu w) f (L.available w))

def peak (f : α → ℝ) (w : Ω) := f (pickMax L f w)

theorem peak_mem (f : α → ℝ) (w : Ω) : pickMax L f w ∈ L.menu w :=
  (Classical.choose_spec (exists_max_image (L.menu w) f (L.available w))).1

theorem le_peak (f : α → ℝ) (w : Ω) (i : α) (hi : i ∈ L.menu w) : f i ≤ peak L f w :=
  (Classical.choose_spec (exists_max_image (L.menu w) f (L.available w))).2 i hi

theorem peak_le (f : α → ℝ) (w : Ω) (r : ℝ) (hr : ∀ i ∈ L.menu w, f i ≤ r) :
    peak L f w ≤ r := hr _ (peak_mem L f w)

def eval (f : α → ℝ) := mean L (peak L f)

theorem eval_shift (f g : α → ℝ) (b : ℝ)
    (h : ∀ w, 0 < L.prob w → ∀ i ∈ L.menu w, f i ≤ g i + b) :
    eval L f ≤ eval L g + b := by
  apply mean_shift
  intro w hw
  exact peak_le L f w _ fun i hi =>
    (h w hw i hi).trans (add_le_add_left (le_peak L g w i hi) _)

variable [DecidableEq α]

def win (A : Finset α) (w : Ω) : ℝ := if (L.menu w ∩ A).Nonempty then 1 else 0

def hit (A : Finset α) := mean L (win L A)

variable [Fintype α]

def flip (i j : α) (A : Finset α) : Finset α := univ.filter fun k => Equiv.swap i j k ∈ A

theorem mem_flip (i j k : α) (A : Finset α) : k ∈ flip i j A ↔ Equiv.swap i j k ∈ A := by
  simp [flip]

theorem flip_twice (i j : α) (A : Finset α) : flip i j (flip i j A) = A := by
  ext k
  simp only [mem_flip, Equiv.swap_apply_self]

/-- Only pairs co-offered with positive probability need to be tested. -/
def Tolerance (ε : ℝ) := ∀ i j, Linked L i j → ∀ A, hit L A ≤ hit L (flip i j A) + ε

def posSet (f : α → ℝ) : Finset α := univ.filter fun k => 0 < f k

omit [DecidableEq α] in
theorem mem_posSet (f : α → ℝ) (i : α) : i ∈ posSet f ↔ 0 < f i := by
  simp [posSet]

/-- Peel off a common amount from the positive scores. -/
def peel (r : ℝ) (f : α → ℝ) (i : α) := if 0 < f i then f i - r else 0

theorem peak_peel (f : α → ℝ) (r : ℝ) (hr : 0 ≤ r) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, 0 < f i → r ≤ f i) (w : Ω) :
    peak L f w = peak L (peel r f) w + r * win L (posSet f) w := by
  unfold win
  split
  next hw =>
    obtain ⟨k, hk⟩ := hw
    obtain ⟨hm, hp⟩ := mem_inter.mp hk
    have hk := h k ((mem_posSet f k).mp hp)
    rw [mul_one]
    apply le_antisymm
    · apply peak_le
      intro i hi
      have ht := le_peak L (peel r f) w i hi
      simp only [peel] at ht
      split at ht <;> linarith
    · rw [← le_sub_iff_add_le]
      apply peak_le
      intro i hi
      unfold peel
      split
      · exact sub_le_sub_right (le_peak L f w i hi) r
      · exact sub_nonneg.mpr (hk.trans (le_peak L f w k hm))
  next hw =>
    have hz (i : α) (hi : i ∈ L.menu w) : f i = 0 := by
      refine le_antisymm (le_of_not_gt fun h' => hw ⟨i, mem_inter.mpr ?_⟩) (hf i)
      exact ⟨hi, (mem_posSet f i).mpr h'⟩
    unfold peak
    rw [hz _ (peak_mem L f w)]
    simp [peel, hz _ (peak_mem L (peel r f) w)]

theorem eval_peel (f : α → ℝ) (r : ℝ) (hr : 0 ≤ r) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, 0 < f i → r ≤ f i) :
    eval L f = eval L (peel r f) + r * hit L (posSet f) := by
  unfold eval hit
  rw [funext (peak_peel L f r hr hf h), mean_add, mean_scale]

/-- A finite layer-cake argument. The error depends only on the score range,
not on the number of labels or on the support of the menu law. -/
theorem eval_flip_aux (i j : α) (ε : ℝ) (he : 0 ≤ ε)
    (hh : ∀ A, hit L A ≤ hit L (flip i j A) + ε) (n : ℕ) (f : α → ℝ)
    (hf : (posSet f).card ≤ n) (R : ℝ) (hR : 0 ≤ R) (hb : ∀ k, 0 ≤ f k ∧ f k ≤ R) :
    eval L f ≤ eval L (fun k => f (Equiv.swap i j k)) + R * ε := by
  induction n using Nat.strong_induction_on generalizing f R with
  | ind n ih =>
    by_cases hp : (posSet f).Nonempty
    · obtain ⟨k, hk, hmin⟩ := exists_min_image (posSet f) f hp
      have hr := (mem_posSet f k).mp hk
      have hlo (a : α) (ha : 0 < f a) := hmin a ((mem_posSet f a).mpr ha)
      have hs : posSet (peel (f k) f) ⊆ posSet f := by
        intro a ha
        rw [mem_posSet, peel] at ha
        split at ha
        · exact (mem_posSet f a).mpr ‹0 < f a›
        · exact False.elim (lt_irrefl _ ha)
      have hc : (posSet (peel (f k) f)).card < n := by
        refine lt_of_lt_of_le (card_lt_card ((ssubset_iff_of_subset hs).mpr ⟨k, hk, ?_⟩)) hf
        simp [mem_posSet, peel, hr]
      have hr' : 0 ≤ R - f k := sub_nonneg.mpr (hb k).2
      have hu (a : α) : 0 ≤ peel (f k) f a ∧ peel (f k) f a ≤ R - f k := by
        unfold peel
        split
        · exact ⟨sub_nonneg.mpr (hlo _ ‹0 < f a›), sub_le_sub_right (hb a).2 _⟩
        · exact ⟨le_rfl, hr'⟩
      have h₁ := ih _ hc _ le_rfl _ hr' hu
      let g := fun a => f (Equiv.swap i j a)
      have h₂ : posSet g = flip i j (posSet f) := by
        ext a
        simp only [mem_posSet, mem_flip, g]
      have h₃ : peel (f k) g = fun a => peel (f k) f (Equiv.swap i j a) := rfl
      rw [eval_peel L f _ hr.le (fun a => (hb a).1) hlo,
        eval_peel L g _ hr.le (fun a => (hb _).1) (fun _ => hlo _), h₂, h₃]
      linarith only [h₁, mul_le_mul_of_nonneg_left (hh (posSet f)) hr.le]
    · have hz (a : α) : f a = 0 := le_antisymm
        (le_of_not_gt fun h => hp ⟨a, (mem_posSet f a).mpr h⟩) (hb a).1
      simp only [funext hz]
      exact le_add_of_nonneg_right (mul_nonneg hR he)

theorem eval_flip (i j : α) (ε : ℝ) (he : 0 ≤ ε) (ht : Tolerance L ε)
    (hl : Linked L i j) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    eval L f ≤ eval L (fun a => f (Equiv.swap i j a)) + ε := by
  simpa only [one_mul] using eval_flip_aux L i j ε he (ht i j hl) _ f le_rfl 1 zero_le_one hf

end
end Coupons
