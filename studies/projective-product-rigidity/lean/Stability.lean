import Cells

/-! # A dimension-free inverse estimate for near equality -/
namespace Projective
open Finset
noncomputable section
variable {I J K : Type} [Fintype J] [Nonempty J]
    {a b p q t : ℝ} {u v x y : J → ℝ} {A : Matrix I J ℝ} {B : Matrix J K ℝ}
    {i j : I} {k l : K}

/-- A scale-invariant penalty on two centered labels on the common index set. -/
def energy (z x y : J → ℝ) : ℝ :=
  (2 * mass z * (mass z - corr z x y) + (moment z x + moment z y)^2) / (mass z)^2

theorem direct_estimate (ha : Interior a) (hb : Interior b)
    (h : Frame (A i) (A j) a p u x) (g : Frame (fun t => B t k) (fun t => B t l) b q v y)
    (ht : Exact (A*B) t) (he : t ≤ a*b) :
    (a*b-t)*((1-a)*(1-b))^2 ≤ a*b*energy (link u v) x y := by
  obtain ⟨h₁,h₂,_,_⟩ := product_cells ha hb h g
  have h₃ := gap_steps ht.1.2.1 (interior_mul ha hb).2 he h₁ h₂
  have h₄ := ht.1.2.2.2 i j k l
  rw [product_loss h g] at h₃
  have hz := link_pos h.2.1 g.2.1
  have h₅ := mul_le_mul_of_nonneg_left
    (loss_upper ha hb (bonds hz h.2.2.1 g.2.2.1)) (mul_pos h.1 g.1).le
  rw [energy,← mul_div_assoc,le_div_iff₀ (pow_pos (mass_pos hz) 2)]
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<4) (mul_pos h.1 g.1))
  linarith only [h₃,h₄,h₅]

theorem inverse_estimate (ha : Interior a) (hb : Interior b)
    (h : Frame (A i) (A j) a p u x) (g : Frame (fun t => B t k) (fun t => B t l) b q v y)
    (ht : 0 ≤ t) (he : t ≤ a*b) (hm : gap (A*B) t i j k l = 0) :
    factor a b * energy (link u v) x y ≤ 4 * (a*b-t)*((1+a)*(1+b))^2 := by
  obtain ⟨_,_,h₁,h₂⟩ := product_cells ha hb h g
  have h₃ := gap_steps_upper ht (interior_mul ha hb).2 he h₁ h₂
  rw [hm,sub_zero] at h₃
  have h₄ := product_deficit ha hb h g
  rw [energy,← mul_div_assoc,div_le_iff₀ (pow_pos (mass_pos (link_pos h.2.1 g.2.1)) 2)]
  apply le_of_mul_le_mul_left _ (mul_pos h.1 g.1)
  linarith only [h₃,h₄]

theorem energy_rounding {z : J → ℝ} (hz : ∀ t, 0 < z t) (hx : ∀ t, UnitBox (x t))
    (hy : ∀ t, UnitBox (y t)) :
    ∑ t, z t * (|x t-rounded x y t| + |y t-rounded x y t|) ≤ mass z * energy z x y := by
  have h := mass_pos hz
  rw [energy, ← mul_div_assoc, le_div_iff₀ (pow_pos h 2)]
  have h₁ := mul_le_mul_of_nonneg_right (rounding hz hx hy) (sq_nonneg (mass z))
  linarith only [h₁,mul_nonneg h.le (sq_nonneg (moment z x + moment z y))]

theorem sign_imbalance {z : J → ℝ} (hz : ∀ t, 0 < z t) (hx : ∀ t, UnitBox (x t))
    (hy : ∀ t, UnitBox (y t)) :
    |2 * moment z (rounded x y)| ≤ mass z * energy z x y + |moment z x + moment z y| := by
  have e : 2 * moment z (rounded x y) =
      - (∑ i, z i * ((x i-rounded x y i) + (y i-rounded x y i))) +
        (moment z x + moment z y) := by
    simp only [moment,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  rw [abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (energy_rounding hz hx hy))
  exact sum_le_sum fun i _ => by
    rw [abs_mul,abs_of_pos (hz i)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hz i).le

/-- All attainable penalties, including every admissible choice of the two scales. -/
def scores (A : Matrix I J ℝ) (B : Matrix J K ℝ) (a b : ℝ) : Set ℝ :=
  {e | ∃ i j k l p q u v x y, Frame (A i) (A j) a p u x ∧
    Frame (fun t => B t k) (fun t => B t l) b q v y ∧ e = energy (link u v) x y}

theorem stability (ha : Interior a) (hb : Interior b)
    (hA : Cap A a) (hB : Cap B b) (ht : Exact (A*B) t) :
    (a*b-t)*((1-a)*(1-b))^2 ≤ a*b*sInf (scores A B a b) ∧
    factor a b*sInf (scores A B a b) ≤ 4*(a*b-t)*((1+a)*(1+b))^2 := by
  have hc := exact_le ht (product_cap ha hb hA hB)
  obtain ⟨i,j,k,l,he⟩ := ht.2
  obtain ⟨p,u,x,h⟩ := frame_rows hA ha i j
  obtain ⟨q,v,y,g⟩ := frame_cols hB hb k l
  have hm : energy (link u v) x y ∈ scores A B a b :=
    ⟨i,j,k,l,p,q,u,v,x,y,h,g,rfl⟩
  have hl : ∀ e ∈ scores A B a b, (a*b-t)*((1-a)*(1-b))^2 / (a*b) ≤ e := by
    rintro _ ⟨_,_,_,_,_,_,_,_,_,_,h',g',rfl⟩
    rw [div_le_iff₀ (interior_mul ha hb).1,mul_comm _ (a*b)]
    exact direct_estimate ha hb h' g' ht hc
  constructor
  · rw [mul_comm (a*b) (sInf _),← div_le_iff₀ (interior_mul ha hb).1]
    exact le_csInf ⟨_,hm⟩ hl
  · exact (mul_le_mul_of_nonneg_left (csInf_le ⟨_,hl⟩ hm) (factor_pos ha hb).le).trans
      (inverse_estimate ha hb h g ht.1.2.1 hc he)

end
end Projective
