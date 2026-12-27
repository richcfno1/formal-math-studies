import Rates
open Filter Topology

open Finset
open scoped Classical
noncomputable section
namespace Frustration
variable {E G : Type*} [AddGroup G]
variable {c : E → Spin G} {a : Spin G} {S B D : Finset E} {t u : E → ℝ} {e : ℝ}

def ray (t : E → ℝ) (d : E → ℕ) (x : ℝ) (i : E) := t i * x ^ d i

def initial (c : E → Spin G) (a : Spin G) (S : Finset E) (t u : E → ℝ) (e : ℝ)
    (d : E → ℕ) (m : ℕ) :=
  ∑ B ∈ atoms c a S, if (∑ i ∈ B, d i) = m then shortfall t u e B else 0

theorem ray_zero {d : E → ℕ} {i : E} (hd : 0 < d i) (t : E → ℝ) :
    Tendsto (fun x => ray t d x i) (𝓝[>] 0) (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [ray, zero_pow hd.ne', mul_zero] using (hx.pow (d i)).const_mul (t i)

theorem ray_admissible {d : E → ℕ} (hd : ∀ i ∈ S, 0 < d i)
    (h : ∀ i ∈ S, |u i| ≤ t i) :
    ∀ᶠ x in 𝓝[>] 0, Window S (ray t d x) (ray u d x) := by
  unfold Window
  apply (eventually_all_finset S).mpr
  intro i hi
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  filter_upwards [hp, (ray_zero (hd i hi) t).eventually (gt_mem_nhds zero_lt_one)] with x hx hx'
  refine ⟨?_, hx'⟩
  rw [ray, ray, abs_mul, abs_of_pos (pow_pos hx _)]
  exact mul_le_mul_of_nonneg_right (h i hi) (by positivity)

theorem atom_ray (t u : E → ℝ) (e : ℝ) (B : Finset E) (d : E → ℕ) (x : ℝ) :
    shortfall (ray t d x) (ray u d x) e B = shortfall t u e B * x ^ (∑ i ∈ B, d i) := by
  simp only [shortfall, ray, prod_mul_distrib, prod_pow_eq_pow_sum]
  ring

theorem monomial_limit {m n : ℕ} {b : ℝ} (h : n < m → b = 0) :
    Tendsto (fun x => b * x ^ n / x ^ m) (𝓝[>] 0) (𝓝 (if n = m then b else 0)) := by
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  rcases lt_trichotomy n m with hn|rfl|hn
  · simp [h hn]
  · rw [ite_eq_left rfl]
    apply (tendsto_const_nhds (x := b)).congr'
    filter_upwards [hp] with x hx
    field_simp
  · rw [ite_eq_right hn.ne']
    have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have ha := (hx.pow (n - m)).const_mul b
    rw [zero_pow (by omega : n - m ≠ 0), mul_zero] at ha
    apply ha.congr'
    filter_upwards [hp] with x hx'
    rw [pow_sub₀ _ hx'.ne' hn.le, mul_div_assoc, div_eq_mul_inv]

theorem leading_defect [Fintype G] {d : E → ℕ} {m : ℕ}
    (hd : ∀ i ∈ S, 0 < d i) (h : ∀ i ∈ S, |u i| ≤ t i) (he : |e| ≤ 1)
    (hm : ∀ B ∈ atoms c a S, (∑ i ∈ B, d i) < m → shortfall t u e B = 0) :
    Tendsto (fun x => gap c a S (ray t d x) (ray u d x) e / x ^ m)
      (𝓝[>] 0) (𝓝 (initial c a S t u e d m)) := by
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  refine transfer c a he (fun i hi => ray_zero (hd i hi) t) (fun i hi => ray_zero (hd i hi) u)
    (ray_admissible hd h) (z := fun x => x ^ m) (hp.mono fun _ hx => (pow_pos hx _).le) ?_
  have H := tendsto_finsetSum (atoms c a S) (fun B hb => monomial_limit (hm B hb))
  simpa only [price, initial, atom_ray, div_eq_mul_inv, sum_mul] using H

end Frustration
