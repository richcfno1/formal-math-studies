import Composition
import Mathlib.Algebra.BigOperators.Field

/-! # Reading the middle factor from opposite endpoint labels -/
namespace Projective
open Finset
variable {I J K : Type} {A : Matrix I J ℝ} {a b c p q : ℝ}
  {i j : I} {k l : J} {u x : I → ℝ} {v y : J → ℝ}

theorem corner_rows (h : Frame (A i) (A j) a p v y) (hk : y k = 1) (hl : y l = -1) :
    gap A a i j k l = 0 := by
  rw [gap,h.2.2.2.1 k,h.2.2.2.1 l,h.2.2.2.2 k,h.2.2.2.2 l,hk,hl]
  ring

theorem corner_cols (h : Frame (fun t => A t k) (fun t => A t l) a p u x)
    (hi : x i = 1) (hj : x j = -1) : gap A a i j k l = 0 := by
  obtain ⟨_,_,_,h₁,h₂⟩ := h
  change ∀ t, A t k = _ at h₁
  change ∀ t, A t l = _ at h₂
  rw [gap,h₁ i,h₁ j,h₂ i,h₂ j,hi,hj]
  ring

theorem matrix_cap_of_split (ha : Interior a) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hx : Signs x) (hy : Signs y) (e : ∀ i j, A i j = u i*v j*(1+a*x i*y j)) :
    Cap A a := by
  have h (i : I) (j : J) : 1-a ≤ 1+a*x i*y j ∧ 1+a*x i*y j ≤ 1+a := by
    rcases hx i with hi|hi <;> rcases hy j with hj|hj <;> rw [hi,hj] <;>
      constructor <;> linarith [ha.1]
  have h0 : 0 < 1-a := by linarith [ha.2]
  have h1 : 0 < 1+a := by linarith [ha.1]
  have hp (i : I) (j : J) := h0.trans_le (h i j).1
  refine ⟨fun i j => by rw [e]; exact mul_pos (mul_pos (hu i) (hv j)) (hp i j),
    ha.1.le, ha.2, ?_⟩
  intro i j k l
  have h2 := mul_le_mul (h i l).1 (h j k).1 h0.le (hp i l).le
  have h3 := mul_le_mul (h i k).2 (h j l).2 (hp j l).le h1.le
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg (1-a)))
    (mul_pos (mul_pos (hu i) (hv k)) (mul_pos (hu j) (hv l))).le
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg (1+a)))
    (mul_pos (mul_pos (hu i) (hv k)) (mul_pos (hu j) (hv l))).le
  rw [gap,e i l,e j k,e i k,e j l]
  linarith

variable [Fintype J] [Nonempty J] {B : Matrix J K ℝ} {r s : K}

variable {u' : J → ℝ}

omit [Nonempty J] in
theorem aligned_last (h : Frame (A i) (A j) a p v y)
    (g : Frame (fun t => B t r) (fun t => B t s) b q u' y)
    (hy : Signs y) (hm : moment (link v u') y = 0) :
    (A*B) i s = p * mass (link v u') * (1-a*b) ∧
    (A*B) j s = mass (link v u') * (1+a*b) := by
  obtain ⟨_,h₁,_,h₂⟩ := entries h g
  have he := (corr_eq (link_pos h.2.1 g.2.1) h.2.2.1 g.2.2.1).mpr ⟨hy,rfl⟩
  rw [h₁,h₂,hm,he]
  constructor <;> ring

/-- An extremizing output pair pins the two corresponding middle rows down to
a common positive column scale, with no unknown normalization left. -/
theorem opposite_rows (ha : Interior a) (hb : Interior b) (hA : Cap A a)
    (h : Frame (fun t => (A*B) t r) (fun t => (A*B) t s) (a*b) p u x)
    (g : Frame (fun t => B t r) (fun t => B t s) b q v y)
    (hi : x i = 1) (hj : x j = -1) :
    Signs y ∧ ∃ w, (∀ t, 0 < w t) ∧ moment (link w v) y = 0 ∧
      (∀ t, A i t = u i*w t*(1+a*y t)) ∧ (∀ t, A j t = u j*w t*(1-a*y t)) := by
  obtain ⟨d,z,t,hf⟩ := frame_rows hA ha i j
  obtain ⟨hs,rfl,hm⟩ := (product_zero ha hb hf g).mp (corner_cols h hi hj)
  obtain ⟨hii,hjj⟩ := aligned_last hf g hs hm
  have h₁ := h.2.2.2.2 i
  have h₂ := h.2.2.2.2 j
  rw [hi,mul_one] at h₁
  rw [hj,mul_neg_one,sub_neg_eq_add] at h₂
  have hab := interior_mul ha hb
  have hui : u i = d * mass (link z v) := mul_right_cancel₀
    (show 1-a*b ≠ 0 by linarith [hab.2]) (h₁.symm.trans hii)
  have huj : u j = mass (link z v) := mul_right_cancel₀
    (show 1+a*b ≠ 0 by linarith [hab.1]) (h₂.symm.trans hjj)
  have hT := mass_pos (link_pos hf.2.1 g.2.1)
  refine ⟨hs,fun l => z l / mass (link z v),fun l => div_pos (hf.2.1 l) hT,?_,?_,?_⟩
  · simp only [moment,link,div_mul_eq_mul_div,← Finset.sum_div]
    change moment (link z v) t / mass (link z v) = 0
    rw [hm,zero_div]
  · intro l
    rw [hui,hf.2.2.2.1 l]
    field_simp
  · intro l
    rw [huj,hf.2.2.2.2 l,mul_div_cancel₀ _ hT.ne']

end Projective
