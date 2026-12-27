import Channels

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}

def column (α : Type*) (i : α) : α → ℝ := fun j => if i = j then 1 else 0

theorem row_bound {α : Type*} [Fintype α] (f : (α → ℝ) →ₗ[ℝ] ℝ) (v e : α → ℝ)
    (h : ∀ i, |v i| ≤ |e i|) :
    |f v| ≤ ∑ i, |e i| * |f (column α i)| := by
  have hv : v = ∑ i, v i • column α i := pi_eq_sum_univ v
  conv_lhs => rw [hv,map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

variable (J : ι → Station) (d : ℕ) (S : Finset ι)

variable (ε : ι → ℝ)

theorem controlled (hr : d ≤ reach J S) :
    ∃ R, 0 ≤ R ∧ controls J d S ε R := by
  obtain ⟨L,hl⟩ := linear_recovery J d S hr
  let f (k : ℕ) := ((lcoeff ℝ k).domRestrict (degreeLT ℝ d)).comp L
  let e : Channel J S → ℝ := fun j => ε j.1
  let g (k : ℕ) := ∑ j, |e j| * |f k (column _ j)|
  have hg (k : ℕ) : 0 ≤ g k := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hp : 0 ≤ ∑ k ∈ Finset.range d, g k := Finset.sum_nonneg fun k _ => hg k
  refine ⟨_,hp,fun p hd hs k => ?_⟩
  by_cases hk : k < d
  · let u : degreeLT ℝ d := ⟨p,embed d p hd⟩
    have he (j : Channel J S) : |observe J d S u j| ≤ |e j| :=
      (hs _ j.1.property _ _ j.2.2.isLt).trans (le_abs_self _)
    have hb : |f k (observe J d S u)| ≤ g k := row_bound _ _ _ he
    have hi : f k (observe J d S u) = p.coeff k := by
      change (L (observe J d S u)).val.coeff k = _
      rw [hl]
    rw [hi] at hb
    exact hb.trans (Finset.single_le_sum (fun i _ => hg i) (Finset.mem_range.mpr hk))
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_le (le_of_not_gt hk)),abs_zero]
  exact hp

theorem controls_mono {R U : ℝ} (h : controls J d S ε R) (hu : R ≤ U) :
    controls J d S ε U := fun p hd hs k => (h p hd hs k).trans hu

end Herald
