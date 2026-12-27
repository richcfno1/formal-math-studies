import Sandwich

/-! # Identifying the two cuts of a single matrix -/
namespace Projective
open Finset
variable {I J : Type} {a p : ℝ} {A : Matrix I J ℝ}
  {w : I → ℝ} {u z x : J → ℝ} {i j : I}

/-- Once two rows see the full range of a common entry bound, their
relative normalization and the scales of every column are forced. -/
theorem scales_forced (ha : Interior a) (f : Frame (A i) (A j) a p u x) (hx : Split x)
    (hz : ∀ j, 0 < z j)
    (hb : ∀ i j, w i*z j*(1-a) ≤ A i j ∧ A i j ≤ w i*z j*(1+a)) :
    ∀ t, u t = w j*z t := by
  have h1 : 0 < 1+a := by linarith [ha.1]
  have h2 : 0 < 1-a := by linarith [ha.2]
  have hp (t : J) (ht : x t = 1) : p*u t ≤ w i*z t ∧ w j*z t ≤ u t := by
    have e := (hb i t).2
    have d := (hb j t).1
    rw [f.2.2.2.1 t,ht,mul_one] at e
    rw [f.2.2.2.2 t,ht,mul_one] at d
    exact ⟨le_of_mul_le_mul_right e h1,le_of_mul_le_mul_right d h2⟩
  have hn (t : J) (ht : x t = -1) : w i*z t ≤ p*u t ∧ u t ≤ w j*z t := by
    have e := (hb i t).1
    have d := (hb j t).2
    rw [f.2.2.2.1 t,ht,mul_neg_one,← sub_eq_add_neg] at e
    rw [f.2.2.2.2 t,ht,mul_neg_one,sub_neg_eq_add] at d
    exact ⟨le_of_mul_le_mul_right e h2,le_of_mul_le_mul_right d h1⟩
  obtain ⟨hs,⟨k,hk⟩,⟨l,hl⟩⟩ := hx
  have he : p*w j = w i := by
    apply le_antisymm
    · apply le_of_mul_le_mul_right _ (hz k)
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hp k hk).2 f.1.le).trans (hp k hk).1
    · apply le_of_mul_le_mul_right _ (hz l)
      rw [mul_assoc]
      exact (hn l hl).1.trans (mul_le_mul_of_nonneg_left (hn l hl).2 f.1.le)
  intro t
  rcases hs t with ht|ht
  · apply le_antisymm _ (hp t ht).2
    apply le_of_mul_le_mul_left _ f.1
    rw [← mul_assoc, he]
    exact (hp t ht).1
  · apply le_antisymm (hn t ht).2
    apply le_of_mul_le_mul_left _ f.1
    rw [← mul_assoc,he]
    exact (hn t ht).1

variable [Fintype I] {D : Matrix I I ℝ}

/-- A single nonconstant sign partition, balanced for the product of
the positive row and column scales. The orientation may reverse. -/
def Balanced (D : Matrix I I ℝ) (a : ℝ) : Prop :=
  ∃ r s x ε, (∀ i, 0 < r i) ∧ (∀ j, 0 < s j) ∧ Split x ∧
    (ε = (1 : ℝ) ∨ ε = -1) ∧ moment (link s r) x = 0 ∧
    ∀ i j, D i j = r i*s j*(1+ε*a*x i*x j)

theorem coherent_balanced (ha : Interior a) (h : Coherent D D D a a a) : Balanced D a := by
  obtain ⟨i,j,_,_,_,_,u,_,r,s,x,y,f,_,hx,hy,hr,hs,hd,hm,_⟩ := h
  have hb (k l : I) : r k*s l*(1-a) ≤ D k l ∧ D k l ≤ r k*s l*(1+a) := by
    rw [hd]
    have hp := mul_pos (hr k) (hs l)
    refine ⟨mul_le_mul_of_nonneg_left ?_ hp.le,mul_le_mul_of_nonneg_left ?_ hp.le⟩ <;>
      rcases hx.1 k with hk|hk <;> rcases hy.1 l with hl|hl <;>
      rw [hk,hl] <;> linarith [ha.1]
  have hu := scales_forced ha f hx hs hb
  have he : -x j = 1 ∨ -x j = -1 := by rcases hx.1 j with e|e <;> simp [e]
  refine ⟨r,s,x,-x j,hr,hs,hx,he,?_,?_⟩
  · have hmul : moment (link u r) x = r j * moment (link s r) x := by
      unfold moment link
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by rw [hu t]; ring
    rw [hmul] at hm
    exact (mul_eq_zero.mp hm).resolve_left (hr j).ne'
  · intro k l
    have h₁ := f.2.2.2.2 l
    rw [hd,hu] at h₁
    have h₂ := mul_left_cancel₀ (mul_pos (hr j) (hs l)).ne' h₁
    have h₃ : x j*y l = - x l := by
      apply mul_left_cancel₀ ha.1.ne'
      linarith
    have h₄ : y l = - x j*x l := by
      rcases hx.1 j with e|e <;> rw [e] at h₃ ⊢ <;> linarith
    rw [hd k l,h₄]
    ring

end Projective
