import Design
/-! A finite linear description of all guaranteed lower-tail profiles.
There is a common rule across all benchmark scenarios. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

structure Certificate (a : ι → ℝ) (β z : ℕ → ℝ) : Prop where
  full : z (Fintype.card ι) ≤ total a - quota β (Fintype.card ι)
  step : ∀ k < Fintype.card ι, ∀ S : Finset ι, S.card ≤ k →
    ((k:ℝ)+1-S.card) * z k ≤ ((k:ℝ)-S.card)*z (k+1) + amt a S - quota β k

def Guarantee (a : ι → ℝ) (β b : ℕ → ℝ) (R : Rule ι) :=
  ∀ h, Feasible β h → ∀ S, b S.card ≤ amt (residual R a h) S

theorem exact_certificate (a : ι → ℝ) (β : ℕ → ℝ) : Certificate a β (tail a β) :=
  ⟨(tail_top a β).le,fun _ hk _ hs => cut_bound a β hk hs⟩

theorem certificate_bound {z : ℕ → ℝ} (hc : Certificate a β z)
    (hk : k ≤ Fintype.card ι) : z k ≤ tail a β k := by
  induction hk using Nat.decreasingInduction with
  | self => rw [tail_top]; exact hc.full
  | of_succ k hk ih =>
    obtain ⟨S,hs,he⟩ := cut_tight a β hk
    apply le_of_mul_le_mul_left _ (denominator hs)
    have hp : 0 ≤ (k:ℝ)-S.card := sub_nonneg.mpr (Nat.cast_le.mpr hs)
    linarith only [hc.step k hk S hs,he,mul_le_mul_of_nonneg_left ih hp]

theorem guarantee_iff (a : ι → ℝ) (hb : Profile β) (b : ℕ → ℝ) :
    (∃ R, Guarantee a β b R) ↔ ∀ k ≤ Fintype.card ι, b k ≤ tail a β k := by
  constructor
  · rintro ⟨R,hr⟩ k hk
    obtain ⟨H,hL,hw⟩ := adversary R a hb
    obtain ⟨S,hs,ht⟩ := hw k hk
    exact (show b k ≤ amt (residual R a H) S by
      rw [← hs]; exact hr _ (ladder_feasible hb hL) S).trans ht
  · intro h
    exact ⟨water a,fun _ hf S => (h _ (card_le_univ S)).trans (water_floor a hb hf S)⟩

theorem polyhedral (a : ι → ℝ) (hb : Profile β) (b : ℕ → ℝ) :
    (∃ R, Guarantee a β b R) ↔
      ∃ z, Certificate a β z ∧ ∀ k ≤ Fintype.card ι, b k ≤ z k := by
  rw [guarantee_iff a hb]
  exact ⟨fun h => ⟨_,exact_certificate a β,h⟩,fun ⟨_,hc,hu⟩ k hk =>
    (hu k hk).trans (certificate_bound hc hk)⟩

theorem simultaneous {Z : Type*} (a : ι → ℝ) (d b : Z → ℕ → ℝ)
    (hd : ∀ j, Profile (d j)) :
    (∃ R, ∀ j, Guarantee a (d j) (b j) R) ↔
      ∀ j, ∃ z, Certificate a (d j) z ∧ ∀ k ≤ Fintype.card ι, b j k ≤ z k := by
  constructor
  · exact fun ⟨R,h⟩ j => (polyhedral a (hd j) _).mp ⟨R,h j⟩
  · intro h
    refine ⟨water a,fun j _ hf S => ?_⟩
    obtain ⟨z,hc,hu⟩ := h j
    have hk := card_le_univ S
    exact ((hu _ hk).trans (certificate_bound hc hk)).trans (water_floor a (hd j) hf S)

theorem shift_tail (a : ι → ℝ) (β : ℕ → ℝ) (t : ℝ) (hk : k ≤ Fintype.card ι) :
    tail (fun i => a i + t) β k = tail a β k + k*t := by
  let x := fun i => a i + t
  have he (S : Finset ι) : amt x S = amt a S + S.card*t := by
    simp [amt,x,sum_add_distrib]
  change tail x β k = _
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [tail_top,tail_top,total,total,he,card_univ]
    ring
  | of_succ k hk ih =>
    push_cast at ih
    apply le_antisymm
    · obtain ⟨S,hs,ht⟩ := cut_tight a β hk
      apply le_of_mul_le_mul_left _ (denominator hs)
      have hu := cut_bound x β hk hs
      rw [ih,he] at hu
      linarith only [ht,hu]
    · obtain ⟨S,hs,ht⟩ := cut_tight x β hk
      apply le_of_mul_le_mul_left _ (denominator hs)
      rw [ih,he] at ht
      linarith only [ht,cut_bound a β hk hs]

theorem tail_order (ha : ∀ i, x i ≤ a i) (hβ : ∀ k ≤ Fintype.card ι, quota β k ≤ quota γ k)
    (hk : k ≤ Fintype.card ι) : tail x γ k ≤ tail a β k := by
  apply certificate_bound (z := tail x γ) _ hk
  have he (S : Finset ι) : amt x S ≤ amt a S := sum_le_sum fun i _ => ha i
  refine ⟨(tail_top x γ).le.trans (sub_le_sub (he _) (hβ _ le_rfl)),fun j hj S hs => ?_⟩
  exact (cut_bound x γ hj hs).trans
    (sub_le_sub (add_le_add_right (he _) _) (hβ _ hj.le))

theorem error_bound (β : ℕ → ℝ) (hd : ∀ i, x i ≤ a i + t) (hk : k ≤ Fintype.card ι) :
    tail x β k ≤ tail a β k + k*t := by
  rw [← shift_tail _ _ _ hk]
  exact tail_order hd (fun _ _ => le_rfl) hk

end Reserve
