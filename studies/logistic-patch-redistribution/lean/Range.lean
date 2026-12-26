import Cone

/-! A sharp open interval with both endpoints tested on isolated pairs. -/
open Finset
noncomputable section
namespace Patch
variable {I : Type*}

def window (H : Habitat I) (p d : I → ℝ) (r : ℝ) : Prop :=
  (∃ i j, H.k j < H.k i ∧ p j / d i < r) ∧
  (∃ i j, H.k j < H.k i ∧ r < p j * H.k i / (d i * H.k j))

variable {H : Habitat I} {p d x : I → ℝ} {r : ℝ}

def bill (r : ℝ) (d : I → ℝ) (i : I) := r * d i

theorem left_test (H : Habitat I) (hp : ∀ j, 0 < p j) (hd : ∀ i, 0 < d i) (r : ℝ) :
    Endpoints H p (bill r d) ↔ ¬∃ i j, H.k j < H.k i ∧ p j / d i < r := by
  constructor
  · rintro h ⟨i,j,hk,hr⟩
    exact ((div_lt_iff₀ (hd i)).mp hr).not_ge (h i j hk).1
  · intro h i j hk
    have he : bill r d i ≤ p j := le_of_not_gt (fun ht =>
      h ⟨i,j,hk,(div_lt_iff₀ (hd i)).mpr ht⟩)
    exact ⟨he,(mul_le_mul_of_nonneg_right he (H.pk j).le).trans
      (mul_le_mul_of_nonneg_left hk.le (hp j).le)⟩

theorem right_test (H : Habitat I) (hp : ∀ j, 0 < p j) (hd : ∀ i, 0 < d i) (r : ℝ) :
    Endpoints H (-p) (-(bill r d)) ↔
    ¬∃ i j, H.k j < H.k i ∧ r < p j * H.k i / (d i * H.k j) := by
  constructor
  · rintro h ⟨i,j,hk,hr⟩
    have he := (h i j hk).2
    simp only [Pi.neg_apply,bill,neg_mul,neg_le_neg_iff,mul_assoc] at he
    exact ((lt_div_iff₀ (mul_pos (hd i) (H.pk j))).mp hr).not_ge he
  · intro h i j hk
    have he : p j * H.k i ≤ r * (d i * H.k j) := le_of_not_gt (fun ht =>
      h ⟨i,j,hk,(lt_div_iff₀ (mul_pos (hd i) (H.pk j))).mpr ht⟩)
    simp only [Pi.neg_apply,bill,neg_mul,neg_le_neg_iff,mul_assoc]
    exact ⟨le_of_mul_le_mul_right (by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hk.le (hp j).le).trans he) (H.pk j),he⟩

variable [Fintype I] {w : I → I → ℝ}

def earned (H : Habitat I) (p x : I → ℝ) := score H p 0 x

def spent (H : Habitat I) (d x : I → ℝ) := score H 0 (-d) x

theorem price_identity (H : Habitat I) (p d x : I → ℝ) (r : ℝ) :
    score H p (bill r d) x = earned H p x - r * spent H d x := by
  unfold earned spent score
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.zero_apply,Pi.neg_apply,bill]
  ring

theorem cost_pos (hd : ∀ i, 0 < d i) (hw : Balanced w) (hx : Steady H w x)
    (hm : x ≠ H.k) : 0 < spent H d x := by
  apply positive _ _ hw hx hm
  · intro i j _
    simp only [Pi.zero_apply,Pi.neg_apply,zero_mul]
    exact ⟨neg_nonpos.mpr (hd i).le,mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (hd i).le) (H.pk j).le⟩
  · intro i _ _ h
    exact (neg_ne_zero.mpr (hd i).ne') h.1

theorem inside_window (hp : ∀ j, 0 < p j) (hd : ∀ i, 0 < d i)
    (hw : Balanced w) (hx : Steady H w x) (hm : x ≠ H.k)
    (hr : earned H p x / spent H d x = r) : window H p d r := by
  have hs : score H p (bill r d) x = 0 := by
    rw [price_identity, (div_eq_iff (cost_pos hd hw hx hm).ne').mp hr,sub_self]
  constructor
  · by_contra hn
    have he := (left_test H hp hd r).mpr hn
    exact (positive he (fun _ j _ h => (hp j).ne' h.2) hw hx hm).ne' hs
  · by_contra hn
    have he := (right_test H hp hd r).mpr hn
    have ht := positive he (fun _ j _ h => (neg_ne_zero.mpr (hp j).ne') h.2) hw hx hm
    rw [opposite,hs,neg_zero] at ht
    exact (lt_irrefl _) ht

theorem realize_window (hp : ∀ j, 0 < p j) (hd : ∀ i, 0 < d i)
    (h : window H p d r) :
    ∃ w x, Full w ∧ Steady H w x ∧ x ≠ H.k ∧ earned H p x / spent H d x = r := by
  obtain ⟨w,x,hw,hx,h1⟩ := obstruction (mt (left_test H hp hd r).mp (not_not.mpr h.1))
  obtain ⟨v,y,hv,hy,h2⟩ := obstruction (mt (right_test H hp hd r).mp (not_not.mpr h.2))
  rw [opposite,neg_neg_iff_pos] at h2
  obtain ⟨u,z,hu,hz,he⟩ := interpolate hw hx hv hy h1.le h2.le
  obtain ⟨_,_,hk,_⟩ := h.1
  have hm := full_moves hu hz hk
  rw [price_identity] at he
  exact ⟨u,z,hu,hz,hm,(div_eq_iff (cost_pos hd (balanced_of_rev hu.1) hz hm).ne').mpr
    (sub_eq_zero.mp he)⟩

theorem attainable_ratios (H : Habitat I) (hp : ∀ j, 0 < p j) (hd : ∀ i, 0 < d i) (r : ℝ) :
    (∃ w x, Balanced w ∧ Steady H w x ∧ x ≠ H.k ∧ earned H p x / spent H d x = r) ↔
      window H p d r := by
  constructor
  · rintro ⟨_,_,hw,hx,hm,hr⟩
    exact inside_window hp hd hw hx hm hr
  · intro h
    obtain ⟨w,x,hw,hx,hm,hr⟩ := realize_window hp hd h
    exact ⟨w,x,balanced_of_rev hw.1,hx,hm,hr⟩

theorem full_ratios (H : Habitat I) (hp : ∀ j, 0 < p j) (hd : ∀ i, 0 < d i) (r : ℝ) :
    (∃ w x, Full w ∧ Steady H w x ∧ x ≠ H.k ∧ earned H p x / spent H d x = r) ↔
      window H p d r := by
  constructor
  · rintro ⟨_,_,hw,hx,hm,hr⟩
    exact inside_window hp hd (balanced_of_rev hw.1) hx hm hr
  · exact realize_window hp hd
end Patch
