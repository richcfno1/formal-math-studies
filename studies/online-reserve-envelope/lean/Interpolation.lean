import Polyhedron
/-! Joint concavity as the reserves and the anonymous benchmark change.
Equality propagates only along common tight cuts of positive width. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

def mix {α : Type*} (t : ℝ) (a x : α → ℝ) (i : α) := (1-t)*a i + t*x i

def slack (a : ι → ℝ) (β : ℕ → ℝ) (k : ℕ) (S : Finset ι) :=
  ((k:ℝ)-S.card)*tail a β (k+1) + amt a S - quota β k -
    ((k:ℝ)+1-S.card)*tail a β k

def bonus (a x : ι → ℝ) (β γ : ℕ → ℝ) (t : ℝ) (k : ℕ) :=
  tail (mix t a x) (mix t β γ) k - mix t (tail a β) (tail x γ) k

theorem mix_profile (hb : Profile β) (hg : Profile γ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Profile (mix t β γ) :=
  ⟨fun k => add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (hb.nonneg k))
    (mul_nonneg ht (hg.nonneg k)),fun _ _ h => add_le_add
      (mul_le_mul_of_nonneg_left (hb.decreasing h) (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left (hg.decreasing h) ht)⟩

omit [Fintype ι] in
theorem mix_sum (a x : ι → ℝ) (t : ℝ) (S : Finset ι) :
    amt (mix t a x) S = (1-t)*amt a S + t*amt x S := by
  simp only [amt,mix,sum_add_distrib,mul_sum]

theorem mix_quota (β γ : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    quota (mix t β γ) k = (1-t)*quota β k + t*quota γ k :=
  mix_sum β γ t _

theorem slack_nonneg (a : ι → ℝ) (β : ℕ → ℝ) (hk : k < Fintype.card ι)
    (hs : S.card ≤ k) : 0 ≤ slack a β k S :=
  sub_nonneg.mpr (cut_bound a β hk hs)

theorem active_subset (a : ι → ℝ) (β : ℕ → ℝ) (hk : k < Fintype.card ι) :
    ∃ S : Finset ι, S.card ≤ k ∧ slack a β k S = 0 := by
  obtain ⟨S,hs,he⟩ := cut_tight a β hk
  exact ⟨S,hs,sub_eq_zero.mpr he.symm⟩

theorem balance_bonus (a x : ι → ℝ) (β γ : ℕ → ℝ) (t : ℝ) (k : ℕ) (S : Finset ι) :
    ((k:ℝ)+1-S.card) * bonus a x β γ t k + slack (mix t a x) (mix t β γ) k S =
    ((k:ℝ)-S.card) * bonus a x β γ t (k+1) +
      (1-t)*slack a β k S + t*slack x γ k S := by
  unfold bonus slack
  rw [mix_sum,mix_quota]
  unfold mix
  ring

theorem full_bonus (a x : ι → ℝ) (β γ : ℕ → ℝ) (t : ℝ) :
    bonus a x β γ t (Fintype.card ι) = 0 := by
  unfold bonus
  rw [tail_top,total,mix_sum,mix_quota]
  simp only [mix,tail_top,total]
  ring

theorem concavity (a x : ι → ℝ) (β γ : ℕ → ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hk : k ≤ Fintype.card ι) : 0 ≤ bonus a x β γ t k := by
  induction hk using Nat.decreasingInduction with
  | self => exact (full_bonus _ _ _ _ _).ge
  | of_succ k hk ih =>
    obtain ⟨S,hs,he⟩ := active_subset (mix t a x) (mix t β γ) hk
    have hb := balance_bonus a x β γ t k S
    rw [he,add_zero] at hb
    apply nonneg_of_mul_nonneg_right _ (denominator hs)
    rw [hb]
    exact add_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hs)) ih)
      (mul_nonneg (sub_nonneg.mpr hu) (slack_nonneg a β hk hs)))
      (mul_nonneg ht (slack_nonneg x γ hk hs))

theorem interpolation_iff (a x : ι → ℝ) (β γ : ℕ → ℝ) (ht : 0 < t) (hu : t < 1)
    (hk : k < Fintype.card ι) :
    bonus a x β γ t k = 0 ↔
    ∃ S : Finset ι, S.card ≤ k ∧ slack a β k S = 0 ∧ slack x γ k S = 0 ∧
      (S.card = k ∨ bonus a x β γ t (k+1) = 0) := by
  have h₀ := concavity a x β γ ht.le hu.le hk
  have h₁ := concavity a x β γ ht.le hu.le hk.le
  constructor
  · intro h
    obtain ⟨S,hs,he⟩ := active_subset (mix t a x) (mix t β γ) hk
    have hb := balance_bonus a x β γ t k S
    rw [he,h,mul_zero,add_zero] at hb
    have hp : 0 ≤ (k:ℝ)-S.card := sub_nonneg.mpr (Nat.cast_le.mpr hs)
    have hy := mul_nonneg hp h₀
    have hz := mul_nonneg (sub_nonneg.mpr hu.le) (slack_nonneg a β hk hs)
    obtain ⟨hj,hx⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg hy hz)
      (mul_nonneg ht.le (slack_nonneg x γ hk hs))).mp hb.symm
    obtain ⟨hv,ha⟩ := (add_eq_zero_iff_of_nonneg hy hz).mp hj
    refine ⟨S,hs,(mul_eq_zero.mp ha).resolve_left (sub_pos.mpr hu).ne',
      (mul_eq_zero.mp hx).resolve_left ht.ne',?_⟩
    rcases mul_eq_zero.mp hv with h'|h'
    · exact Or.inl (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp h').symm)
    · exact Or.inr h'
  · rintro ⟨S,hs,ha,hx,hv⟩
    have hb := balance_bonus a x β γ t k S
    have hy : ((k:ℝ)-S.card) * bonus a x β γ t (k+1) = 0 := by
      rcases hv with h|h
      · rw [h,sub_self,zero_mul]
      · rw [h,mul_zero]
    rw [hy,ha,hx,mul_zero,mul_zero,zero_add,zero_add] at hb
    exact (mul_eq_zero.mp ((add_eq_zero_iff_of_nonneg
      (mul_nonneg (denominator hs).le h₁) (slack_nonneg _ _ hk hs)).mp hb).1).resolve_left
      (denominator hs).ne'

end Reserve
