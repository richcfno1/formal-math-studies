import Weights

/-! # The exact slack of a rectangle in a product -/
namespace Projective
open Finset
variable {I J K : Type} [Fintype J]
  {A : Matrix I J ℝ} {B : Matrix J K ℝ} {a b p q : ℝ}
  {i j : I} {k l : K} {u v x y : J → ℝ}

theorem cell {U V : J → ℝ}
    (h : ∀ t, U t = p * u t * (1+a*x t))
    (g : ∀ t, V t = q * v t * (1+b*y t)) :
    ∑ t, U t * V t = p*q * (mass (link u v) + a*moment (link u v) x +
      b*moment (link u v) y + a*b*corr (link u v) x y) := by
  unfold mass moment corr link
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [h t,g t]
  ring

theorem entries (h : Frame (A i) (A j) a p u x)
    (g : Frame (fun t => B t k) (fun t => B t l) b q v y) :
    let T := mass (link u v)
    let U := moment (link u v) x
    let V := moment (link u v) y
    let W := corr (link u v) x y
    (A*B) i k = p*q * (T + a*U + b*V + a*b*W) ∧
    (A*B) i l = p * (T + a*U - b*V - a*b*W) ∧
    (A*B) j k = q * (T - a*U + b*V - a*b*W) ∧
    (A*B) j l = T - a*U - b*V + a*b*W := by
  have h' (t : J) : A j t = 1 * u t * (1+(-a)*x t) := by rw [h.2.2.2.2 t]; ring
  have g' (t : J) : B t l = 1 * v t * (1+(-b)*y t) := by linarith [g.2.2.2.2 t]
  refine ⟨cell h.2.2.2.1 g.2.2.2.1,?_,?_,?_⟩
  · rw [Matrix.mul_apply, cell h.2.2.2.1 g']; ring
  · rw [Matrix.mul_apply, cell h' g.2.2.2.1]; ring
  · rw [Matrix.mul_apply, cell h' g']; ring

theorem product_loss (h : Frame (A i) (A j) a p u x)
    (g : Frame (fun t => B t k) (fun t => B t l) b q v y) :
    gap (A*B) (a*b) i j k l =
      p*q * loss a b (mass (link u v)) (moment (link u v) x)
        (moment (link u v) y) (corr (link u v) x y) := by
  obtain ⟨e₁,e₂,e₃,e₄⟩ := entries h g
  rw [gap,e₁,e₂,e₃,e₄,loss]
  ring

variable [Nonempty J]

theorem product_deficit (ha : Interior a) (hb : Interior b)
    (h : Frame (A i) (A j) a p u x) (g : Frame (fun t => B t k) (fun t => B t l) b q v y) :
    let z := link u v
    p*q * (factor a b * (2*mass z*(mass z-corr z x y) + (moment z x + moment z y)^2))
      ≤ gap (A*B) (a*b) i j k l := by
  rw [product_loss h g]
  exact mul_le_mul_of_nonneg_left
    (loss_bound ha hb (bonds (link_pos h.2.1 g.2.1) h.2.2.1 g.2.2.1)) (mul_pos h.1 g.1).le

theorem product_zero (ha : Interior a) (hb : Interior b)
    (h : Frame (A i) (A j) a p u x) (g : Frame (fun t => B t k) (fun t => B t l) b q v y) :
    gap (A*B) (a*b) i j k l = 0 ↔ Signs x ∧ x = y ∧ moment (link u v) x = 0 := by
  have hz := link_pos h.2.1 g.2.1
  rw [product_loss h g, mul_eq_zero, or_iff_right (mul_pos h.1 g.1).ne',
    loss_zero ha hb (bonds hz h.2.2.1 g.2.2.1), corr_eq hz h.2.2.1 g.2.2.1]
  exact ⟨fun ⟨⟨hs,he⟩,hm,_⟩ => ⟨hs,he,hm⟩,fun ⟨hs,he,hm⟩ => ⟨⟨hs,he⟩,hm,he ▸ hm⟩⟩

theorem product_cap (ha : Interior a) (hb : Interior b)
    (hA : Cap A a) (hB : Cap B b) : Cap (A*B) (a*b) := by
  refine ⟨pos_mul hA.1 hB.1,(interior_mul ha hb).1.le,(interior_mul ha hb).2,?_⟩
  intro i j k l
  obtain ⟨p,u,x,h⟩ := frame_rows hA ha i j
  obtain ⟨q,v,y,g⟩ := frame_cols hB hb k l
  have hz := link_pos h.2.1 g.2.1
  have he := bonds hz h.2.2.1 g.2.2.1
  apply le_trans _ (product_deficit ha hb h g)
  exact mul_nonneg (mul_pos h.1 g.1).le (mul_nonneg (factor_pos ha hb).le
    (add_nonneg (mul_nonneg (mul_pos (by norm_num) he.1).le
      (sub_nonneg.mpr he.2.2.2.2.2.2.1)) (sq_nonneg _)))

/-- Equality holds precisely at an aligned, balanced pair of endpoint labels. -/
theorem exact_product_iff (ha : Interior a) (hb : Interior b)
    (hA : Cap A a) (hB : Cap B b) :
    Exact (A*B) (a*b) ↔ ∃ i j k l p q u v x,
      Frame (A i) (A j) a p u x ∧ Frame (fun t => B t k) (fun t => B t l) b q v x ∧
      Split x ∧ moment (link u v) x = 0 := by
  constructor
  · rintro ⟨_,i,j,k,l,he⟩
    obtain ⟨p,u,x,h⟩ := frame_rows hA ha i j
    obtain ⟨q,v,y,g⟩ := frame_cols hB hb k l
    obtain ⟨hs,rfl,hm⟩ := (product_zero ha hb h g).mp he
    exact ⟨i,j,k,l,p,q,u,v,x,h,g,balanced_split (link_pos h.2.1 g.2.1) hs hm,hm⟩
  · rintro ⟨i,j,k,l,p,q,u,v,x,h,g,hs,hm⟩
    exact ⟨product_cap ha hb hA hB,i,j,k,l,(product_zero ha hb h g).mpr ⟨hs.1,rfl,hm⟩⟩

end Projective
