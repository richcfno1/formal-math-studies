import Prefix

/-! Redistributing the width of two adjacent intervals. -/
open Filter
open scoped Topology
open Finset
noncomputable section
namespace Menu
variable {b V R : ℝ} {r w : ℕ → ℝ} {n k : ℕ}
variable {g : ℝ}
variable {t : ℝ}

def bend (g t : ℝ) : ℕ → ℝ
  | 0 => g+t
  | 1 => g^2/(g+t)
  | _+2 => g

theorem bend_ladder (hg : 1 < g) (ht : 0 < t) (hu : g+t < g^2) :
    Ladder (bend g t) := by
  rintro (_|_|k)
  · exact hg.trans (lt_add_of_pos_right _ ht)
  · exact (one_lt_div (add_pos (zero_lt_one.trans hg) ht)).mpr hu
  exact hg

theorem bend_price (hg : 1 < g) (ht : 0 < t) (n : ℕ) :
    price (bend g t) (n+2) = g^(n+2) := by
  induction n with
  | zero =>
    rw [show (0:ℕ)+2 = 1+1 by rfl,price_step,price_step,price_zero]
    simp [bend,mul_div_cancel₀ _ (add_pos (zero_lt_one.trans hg) ht).ne']
  | succ n ih =>
    rw [price_step,ih,pow_succ]
    rfl

theorem bend_scale (hg : 1 < g) (ht : 0 < t) (b : ℝ) (n : ℕ) :
    (g+t)*(scale b (bend g t) (n+2) - factor b g^(n+2)) =
      (1-b)*b*factor b g^n*t^2 := by
  induction n with
  | zero =>
    rw [show (0:ℕ)+2 = 1+1 by rfl,scale_step,scale_step,show scale b (bend g t) 0 = 1 by simp [scale]]
    have hs := add_pos (zero_lt_one.trans hg) ht
    simp only [factor,bend,pow_zero]
    field_simp
    ring
  | succ n ih =>
    rw [scale_step,pow_succ,pow_succ _ n]
    change (g+t)*(scale b (bend g t) (n+2)*factor b g - _) = _
    linear_combination (factor b g) * ih

theorem bend_deficit (hb : Mix b) (hg : 1 < g) (ht : 0 < t) (hu : g+t < g^2) (n : ℕ) :
    let P := scale b (bend g t) (n+2)
    let Q := factor b g^(n+2)
    (g+t)*(P-(1-b))*(Q-(1-b))*(benchmark (n+2) b g - value b P) =
      (1-b)^2*b^2*factor b g^n*t^2 := by
  unfold benchmark
  have h := value_difference hb (scale_ge hb (bend_ladder hg ht hu) (n+2)) (base_ge hb hg (n+2))
  dsimp only
  linear_combination (g+t)*h + ((1-b)*b)*bend_scale hg ht b n

theorem bend_control (hb : Mix b) (hg : 1 < g) (ht : 0 < t) (hu : g+t < g^2) (n : ℕ) :
    g * (benchmark (n+2) b g - value b (scale b (bend g t) (n+2))) ≤
      (1-b)^2*factor b g^n*t^2 := by
  let P := scale b (bend g t) (n+2)
  let Q := factor b g^(n+2)
  have hr := bend_ladder hg ht hu
  have hP : b ≤ P-(1-b) := by linarith only [show 1 ≤ P from scale_ge hb hr (n+2)]
  have hQ : b ≤ Q-(1-b) := by linarith only [show 1 ≤ Q from base_ge hb hg (n+2)]
  have h₁ := mul_le_mul hP hQ hb.1.le (hb.1.le.trans hP)
  have hg' := zero_lt_one.trans hg
  have hm := mul_le_mul (le_add_of_nonneg_right (a := g) ht.le) h₁
    (mul_self_nonneg b) (add_pos hg' ht).le
  have ho := weights_opt hb hr (Nat.succ_pos (n+1))
  rw [bend_price hg ht] at ho
  have h := sub_nonneg.mpr (optimum_bound hb hg (Nat.succ_pos (n+1)) ho.1 ho.2)
  have hc := mul_le_mul_of_nonneg_right hm h
  have he := bend_deficit hb hg ht hu n
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hb.1)).mp
  dsimp only [P,Q] at hc he
  linarith only [hc,he]

theorem linear_failure (hb : Mix b) (hg : 1 < g) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    ∃ r w R, Feasible (n+2) (g^(n+2)) r w ∧ Guarantees (n+2) (g^(n+2)) b r w R ∧
      K*(benchmark (n+2) b g - R) < r 0 - g := by
  let C := K*(1-b)^2*factor b g^n
  have hg' := zero_lt_one.trans hg
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), g+t < g^2 :=
    (continuous_const.add continuous_id').continuousAt.eventually
      (gt_mem_nhds (by simpa using (show g < g^2 by nlinarith)))
  have hc : ∀ᶠ t in 𝓝 (0:ℝ), C*t < g :=
    (continuous_const.mul continuous_id').continuousAt.eventually
      (gt_mem_nhds (by simpa using hg'))
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hu',hc'⟩ := (hp.and ((hu.and hc).filter_mono nhdsWithin_le_nhds)).exists
  have ho := weights_opt hb (bend_ladder hg ht hu') (Nat.succ_pos (n+1))
  rw [bend_price hg ht] at ho
  refine ⟨_,_,_,ho.1,ho.2,?_⟩
  rw [bend,add_sub_cancel_left]
  apply lt_of_mul_lt_mul_left _ hg'.le
  unfold C at hc'
  linarith only [mul_le_mul_of_nonneg_left (bend_control hb hg ht hu' n) hK,
    mul_lt_mul_of_pos_right hc' ht]

end Menu
