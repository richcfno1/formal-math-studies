import Windows

noncomputable section
namespace Lump
open Finset

/-- Lower bound from a bounded polynomial in the three-dimensional measurement space. -/
theorem dual {R : ℝ → ℝ → Prop} {L e : ℝ} (h : Bound R L) (A B C : ℝ)
    (he : 0 < e) (hf : ∀ s t, Can R s t → |A+B*(t-s)-C*s*t| ≤ e) :
    (A+2*B+C)/e ≤ L := by
  apply (div_le_iff₀ he).mpr
  apply le_trans (le_abs_self _)
  apply h _ (A-C) (A-2*B+C) e he.le
  intro s t hst
  convert hf s t hst using 2
  unfold sample
  ring

variable {p q L : ℝ}

theorem prod_lower {s t : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (st : square p q s t) :
    -p*q ≤ s*t := by
  obtain ⟨hs,hs',ht,ht'⟩ := st
  rcases le_total 0 s with h|h
  · nlinarith
  · nlinarith

theorem full_lower (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q)
    (h : Bound (square p q) L) : fullRate p q ≤ L := by
  have hd : 0 < q*(p+q) := by positivity
  have e : fullRate p q = (q^2-p*q+2*0+2)/(q*(p+q)) := by
    unfold fullRate
    ring
  rw [e]
  apply dual h _ _ _ hd
  intro s t hst
  have lo := prod_lower hp hq hst.2.2
  obtain ⟨hs,hs',ht,ht'⟩ := hst.2.2
  have hi : s*t ≤ q^2 := by
    rcases le_total 0 s with hs0|hs0
    · nlinarith
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hs0 (show 0 ≤ t + q by linarith)]
  rw [abs_le]
  constructor <;> nlinarith

theorem up_bracket {s t : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q)
    (st : rising p q s t) :
    0 ≤ (p+q)*s*t+p*q*(t-s) ∧ (p+q)*s*t+p*q*(t-s) ≤ q^2*(p+q) := by
  obtain ⟨⟨hs,_,_,ht⟩,hst⟩ := st
  have hu : 0 ≤ p+q := by linarith
  constructor
  · rcases le_total 0 ((p+q)*s+p*q) with h|h
    · linarith [mul_nonneg hu (sq_nonneg s), mul_nonneg h (sub_nonneg.mpr hst)]
    · linarith [mul_nonneg (sq_nonneg q) (show 0 ≤ s+p by linarith),
        mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr ht)]
  · linarith [mul_nonneg hu (mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ q+s by linarith)),
      mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hst)]

theorem up_lower (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q)
    (h : Bound (rising p q) L) : upRate p q ≤ L := by
  have hd : 0 < q^2*(p+q) := by positivity
  have e : upRate p q = (q^2*(p+q)+2*(-(2*p*q))+2*(p+q))/(q^2*(p+q)) := by
    unfold upRate
    field_simp
    ring
  rw [e]
  apply dual h _ _ _ hd
  intro s t hst
  obtain ⟨lo,hi⟩ := up_bracket hp hq hpq hst.2.2
  rw [abs_le]
  constructor <;> linarith

theorem down_lower (hq : 0 < q) (hpq : p ≤ q)
    (h : Bound (falling p q) L) : downRate q ≤ L := by
  have e : downRate q = (q^2+2*(2*q)+2)/q^2 := by
    unfold downRate
    field_simp
    ring
  rw [e]
  apply dual h _ _ _ (sq_pos_of_pos hq)
  intro s t hst
  obtain ⟨⟨_,hs,ht,_⟩,he⟩ := hst.2.2
  have hn : 0 ≤ q+t := by linarith
  rw [abs_le]
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hs) hn]
  · linarith [mul_nonneg (sub_nonneg.mpr he) hn, sq_nonneg t]

end Lump
