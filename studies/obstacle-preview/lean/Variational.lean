import Obstacle

noncomputable section
namespace Preview
variable {ι : Type*} [Fintype ι]

namespace Net
variable (G : Net ι)

variable {m : ι → ℝ}

def balanced (m : ι → ℝ) := ∀ i j, m i * G.K i j = m j * G.K j i

def form (m x y : ι → ℝ) := ∑ i, m i * x i * (y i - G.mix y i)

def energy (m f x : ι → ℝ) := G.form m x x / 2 - ∑ i, m i * f i * x i

theorem swap (hm : G.balanced m) (x y : ι → ℝ) :
    ∑ i, m i * x i * G.mix y i = ∑ i, m i * y i * G.mix x i := by
  simp only [mix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linarith only [congrArg (fun t => t * x j * y i) (hm j i)]

theorem form_symm (hm : G.balanced m) (x y : ι → ℝ) : G.form m x y = G.form m y x := by
  simp only [form,mul_sub,Finset.sum_sub_distrib,G.swap hm x y]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem coercive (hm : G.balanced m) (hp : ∀ i, 0 < m i) (x : ι → ℝ) :
    (∑ i, m i * (x i ^ 2 / G.w i) * (G.w i - G.mix G.w i)) ≤ G.form m x x := by
  let y := fun i => x i ^ 2 / G.w i
  have hy (i : ι) : y i * G.w i = x i ^ 2 := div_mul_cancel₀ _ (G.pos i).ne'
  have pair (i j : ι) : 2 * x i * x j ≤ y i * G.w j + G.w i * y j := by
    apply le_of_mul_le_mul_left _ (mul_pos (G.pos i) (G.pos j))
    linarith only [sq_nonneg (G.w j * x i - G.w i * x j),
      congrArg (fun z => z * G.w j ^ 2) (hy i),
      congrArg (fun z => z * G.w i ^ 2) (hy j)]
  have row (i : ι) : 2 * (m i * x i * G.mix x i) ≤
      m i * y i * G.mix G.w i + m i * G.w i * G.mix y i := by
    simp only [mix,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      linarith only [mul_le_mul_of_nonneg_left (pair i j) (mul_nonneg (hp i).le (G.nonneg i j))]
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => row i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,G.swap hm G.w y] at he
  have hh : ∑ i, m i * y i * G.w i = ∑ i, m i * x i * x i := by
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,hy,sq,mul_assoc]
  change (∑ i, m i * y i * (G.w i - G.mix G.w i)) ≤ G.form m x x
  simp only [form,mul_sub, Finset.sum_sub_distrib,hh]
  linarith only [he]

theorem positive_definite (hm : G.balanced m) (hp : ∀ i, 0 < m i)
    {x : ι → ℝ} (hx : x ≠ 0) : 0 < G.form m x x := by
  apply lt_of_lt_of_le _ (G.coercive hm hp x)
  have he (i : ι) : 0 < G.w i - G.mix G.w i := sub_pos.mpr (G.strict i)
  have hh : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨j,hj⟩ := hh
  exact Finset.sum_pos' (fun i _ => mul_nonneg (mul_nonneg (hp i).le
    (div_nonneg (sq_nonneg _) (G.pos i).le)) (he i).le)
    ⟨j,Finset.mem_univ _,mul_pos (mul_pos (hp j)
      (div_pos (sq_pos_of_ne_zero hj) (G.pos j))) (he j)⟩

theorem expansion (hm : G.balanced m) (f x y : ι → ℝ) :
    G.energy m f y - G.energy m f x = G.form m (y-x) (y-x)/2 +
      ∑ i, m i * (y i - x i) * (x i - G.mix x i - f i) := by
  have h : G.form m (y-x) (y-x) =
      G.form m y y - G.form m x y - G.form m y x + G.form m x x := by
    simp only [form,mix_sub,Pi.sub_apply,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e : ∑ i, m i * (y i - x i) * (x i - G.mix x i - f i) =
      G.form m y x - G.form m x x - ∑ i, m i * f i * y i + ∑ i, m i * f i * x i := by
    simp only [form,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h,e,G.form_symm hm x y,energy,energy]
  ring

theorem minimum (hm : G.balanced m) (hp : ∀ i, 0 < m i) {l u y : ι → ℝ}
    (f : ι → ℝ) (hl : l ≤ y) (hu : y ≤ u) (hn : y ≠ G.sol l u f) :
    G.energy m f (G.sol l u f) < G.energy m f y := by
  apply sub_pos.mp
  rw [G.expansion hm]
  refine add_pos_of_pos_of_nonneg (half_pos (G.positive_definite hm hp
    (sub_ne_zero.mpr hn))) (Finset.sum_nonneg fun i _ => ?_)
  rw [mul_assoc]
  apply mul_nonneg (hp i).le
  rcases lt_trichotomy (y i) (G.sol l u f i) with h|h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le)
      (by linarith only [G.above ((hl i).trans_lt h)])
  · rw [h,sub_self,zero_mul]
  exact mul_nonneg (sub_nonneg.mpr h.le) (by linarith only [G.below (h.trans_le (hu i))])

end Net
end Preview
