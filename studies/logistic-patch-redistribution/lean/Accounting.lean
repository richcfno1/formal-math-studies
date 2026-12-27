import Continuity

/-! Two independent signed valuations of the gain and loss coordinates. -/
open Finset Filter Topology
noncomputable section
namespace Patch
variable {I : Type*}

def Endpoints (H : Habitat I) (p d : I → ℝ) :=
  ∀ i j, H.k j < H.k i → d i ≤ p j ∧ d i * H.k j ≤ p j * H.k i

def AvoidsZero (H : Habitat I) (p d : I → ℝ) :=
  ∀ i j, H.k j < H.k i → ¬(d i = 0 ∧ p j = 0)

def rate (p d x : I → ℝ) (i j : I) := p j / x j - d i / x i

variable {H : Habitat I} {p d x : I → ℝ} {w q : I → I → ℝ}

/-- Affine interpolation on the allowed open interval of ratios. -/
theorem interior_rate (he : Endpoints H p d) {i j : I}
    (hj : 0 < x j) (lo : H.k j < x j) (mid : x j < x i) (hi : x i < H.k i) :
    0 ≤ rate p d x i j ∧ (rate p d x i j = 0 ↔ d i = 0 ∧ p j = 0) := by
  have hi' := hj.trans mid
  have hk := lo.trans (mid.trans hi)
  obtain ⟨h1,h2⟩ := he i j hk
  have g : 0 < H.k i * x j - H.k j * x i := by
    have h := mul_lt_mul_of_pos_right hi (H.pk j)
    have h' := mul_lt_mul_of_pos_left lo (H.pk i)
    nlinarith
  have hd := sub_pos.mpr hk
  have hmid := sub_pos.mpr mid
  have ht : (p j * x i - d i * x j) * (H.k i - H.k j) =
      (p j - d i) * (H.k i * x j - H.k j * x i) +
      (p j * H.k i - d i * H.k j) * (x i - x j) := by ring
  have a := mul_nonneg (sub_nonneg.mpr h1) g.le
  have b := mul_nonneg (sub_nonneg.mpr h2) hmid.le
  constructor
  · apply sub_nonneg.mpr
    rw [div_le_div_iff₀ hi' hj]
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ hd
    rw [ht]
    exact add_nonneg a b
  · constructor
    · intro h
      have hs := (div_eq_div_iff hj.ne' hi'.ne').mp (sub_eq_zero.mp h)
      rw [hs, sub_self,zero_mul] at ht
      have eq := (mul_eq_zero.mp (show (p j - d i) * (H.k i * x j - H.k j * x i) = 0 by
        linarith only [ht,a,b])).resolve_right g.ne'
      rw [sub_eq_zero.mp eq] at hs
      have hz : d i = 0 :=
        (mul_eq_zero.mp (show d i * (x i - x j) = 0 by rw [mul_sub,hs,sub_self])).resolve_right
          hmid.ne'
      exact ⟨hz,(sub_eq_zero.mp eq).trans hz⟩
    · rintro ⟨h1',h2'⟩
      simp [rate,h1',h2']

variable [Fintype I]

def score (H : Habitat I) (p d x : I → ℝ) :=
  ∑ i, H.a i * (p i * max (x i - H.k i) 0 - d i * max (H.k i - x i) 0)

omit [Fintype I] in
theorem local_value (H : Habitat I) (p d : I → ℝ) (hx : ∀ i, 0 < x i) (i : I) :
    H.a i * (p i * max (x i - H.k i) 0 - d i * max (H.k i - x i) 0) =
    p i / x i * takeIn (growth H x) i - d i / x i * give (growth H x) i := by
  have hp := mul_pos (H.pa i) (hx i)
  unfold takeIn give growth
  rcases le_total (x i) (H.k i) with h|h
  · have hg := mul_nonneg hp.le (sub_nonneg.mpr h)
    rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),
      max_eq_right (neg_nonpos.mpr hg),max_eq_left hg]
    field_simp [(hx i).ne']
    ring
  · have hg := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h)
    rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),
      max_eq_left (neg_nonneg.mpr hg),max_eq_right hg]
    field_simp [(hx i).ne']
    ring

theorem accounting (p d : I → ℝ) (hx : ∀ i, 0 < x i)
    (hq : Plan x (give (growth H x)) (takeIn (growth H x)) q) :
    score H p d x = ∑ i, ∑ j, q i j * rate p d x i j := by
  unfold score
  simp_rw [local_value H p d hx,← hq.row,← hq.col,rate,mul_sub,sum_sub_distrib]
  rw [sum_comm (f := fun i j => q i j * (p j / x j))]
  simp only [← sum_mul,mul_comm]

theorem active (hx : ∀ i, 0 < x i)
    (hq : Plan x (give (growth H x)) (takeIn (growth H x)) q) {i j : I}
    (h : 0 < q i j) : H.k j < x j ∧ x j < x i ∧ x i < H.k i := by
  have hg : 0 < give (growth H x) i := by
    rw [← hq.row]
    exact sum_pos' (fun l _ => hq.nn i l) ⟨j,mem_univ _,h⟩
  have ht : 0 < takeIn (growth H x) j := by
    rw [← hq.col]
    exact sum_pos' (fun l _ => hq.nn l j) ⟨i,mem_univ _,h⟩
  simp only [give,takeIn,lt_max_iff,lt_self_iff_false,or_false,neg_pos,growth] at hg ht
  exact ⟨sub_neg.mp (neg_of_mul_neg_right ht (mul_pos (H.pa j) (hx j)).le),hq.desc i j h,
    sub_pos.mp (pos_of_mul_pos_right hg (mul_pos (H.pa i) (hx i)).le)⟩

theorem plan_of_state (hw : Balanced w) (hx : Steady H w x) :
    ∃ q, Plan x (give (growth H x)) (takeIn (growth H x)) q := by
  rw [funext hx.eqn]
  exact cuts_plan (necessary hw x)

theorem nonnegative (he : Endpoints H p d) (hx : ∀ i, 0 < x i)
    (hq : Plan x (give (growth H x)) (takeIn (growth H x)) q) (i j : I) :
    0 ≤ q i j * rate p d x i j := by
  rcases (hq.nn i j).eq_or_lt with h|h
  · simp [← h]
  obtain ⟨l,m,u⟩ := active hx hq h
  exact mul_nonneg h.le (interior_rate he (hx j) l m u).1

theorem lower_bound (he : Endpoints H p d) (hw : Balanced w) (hx : Steady H w x) :
    0 ≤ score H p d x := by
  obtain ⟨q,hq⟩ := plan_of_state hw hx
  rw [accounting p d hx.pos hq]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => nonnegative he hx.pos hq i j

theorem equality (he : Endpoints H p d) (hx : ∀ i, 0 < x i)
    (hq : Plan x (give (growth H x)) (takeIn (growth H x)) q) :
    score H p d x = 0 ↔ ∀ i j, 0 < q i j → d i = 0 ∧ p j = 0 := by
  have hn := nonnegative he hx hq
  rw [accounting p d hx hq,sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg (fun j _ => hn i j))]
  constructor
  · intro h i j hij
    have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => hn i j)).mp
      (h i (mem_univ _)) j (mem_univ _)
    obtain ⟨l,m,u⟩ := active hx hq hij
    exact (interior_rate he (hx j) l m u).2.mp ((mul_eq_zero.mp hz).resolve_left hij.ne')
  · intro h i _
    apply sum_eq_zero
    intro j _
    rcases (hq.nn i j).eq_or_lt with hz|hz
    · simp [← hz]
    obtain ⟨l,m,u⟩ := active hx hq hz
    rw [(interior_rate he (hx j) l m u).2.mpr (h i j hz),mul_zero]

theorem positive (he : Endpoints H p d) (ha : AvoidsZero H p d)
    (hw : Balanced w) (hx : Steady H w x) (hm : x ≠ H.k) : 0 < score H p d x := by
  apply (lower_bound he hw hx).lt_of_ne
  intro hz
  obtain ⟨q,hq⟩ := plan_of_state hw hx
  have h0 (i j : I) : q i j = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (hq.nn i j) (Ne.symm hn)
    obtain ⟨l,m,u⟩ := active hx.pos hq hp
    exact ha i j (l.trans (m.trans u)) ((equality he hx.pos hq).mp hz.symm i j hp)
  apply hm
  funext i
  have hf := split_net (growth H x) i
  rw [← hq.row,← hq.col] at hf
  simp only [h0,sum_const_zero,sub_zero,growth] at hf
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_left
    (mul_pos (H.pa i) (hx.pos i)).ne')).symm
end Patch
