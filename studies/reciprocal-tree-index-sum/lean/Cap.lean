import Reciprocal

namespace Gao

open SimpleGraph
open scoped Classical
noncomputable section

def net (u : ℝ) := 10*gain u - frac u ^ 2

theorem single {x : ℝ} (h : 0 ≤ x) : net x < 99 := by
  unfold net gain frac
  field_simp
  nlinarith

theorem linear {x : ℝ} (h : 0 ≤ x) : net x ≤ 10*x := by
  have z : gain x ≤ x := by
    unfold gain
    field_simp
    nlinarith
  unfold net
  linarith [sq_nonneg (frac x)]

variable {V : Type} (s : Finset V) (f : V → ℝ) (h : ∀ v, 0 ≤ f v)
include h

theorem crossTerms :
    (∑ v ∈ s, f v ^ 2) ≤ (∑ v ∈ s, f v) ^ 2 := by
  rw [sq (∑ v ∈ s, f v),Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=f) (fun u _ => h u) hv) (h v)

theorem netBound : (∑ v ∈ s, net (f v)) ≤ 10 * ∑ v ∈ s, f v := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => linear (h v)

theorem cap :
    (∑ v ∈ s, net (f v)) + (∑ v ∈ s, f v ^ 2) - (∑ v ∈ s, f v)^2 < 99 := by
  by_cases z : ∀ v ∈ s, f v ≤ 5
  · have a : (∑ v ∈ s, f v ^ 2) ≤ 5 * ∑ v ∈ s, f v := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v hv => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (z v hv) (h v)
    nlinarith [netBound s f h, sq_nonneg ((∑ v ∈ s, f v)-15/2)]
  push Not at z
  obtain ⟨x,hx,p⟩ := z
  rw [← Finset.sum_erase_add _ (fun v => net (f v)) hx,
    ← Finset.sum_erase_add _ (fun v => f v ^ 2) hx,← Finset.sum_erase_add _ f hx]
  have q : 0 ≤ ∑ v ∈ s.erase x, f v := Finset.sum_nonneg fun v _ => h v
  nlinarith [single (h x),netBound (s.erase x) f h, crossTerms (s.erase x) f h,
    mul_nonneg (sub_nonneg.mpr p.le) q]

omit h in
theorem Rooted.capSum [Fintype V] {G : SimpleGraph V} (R : Rooted G) :
    Gao.total F G - Gao.total F (star (Fintype.card V)) < 99/10 := by
  have H := cap R.tail (w G) R.nz
  simp only [net,Finset.sum_sub_distrib,← Finset.mul_sum] at H
  have D := R.deficitLB
  unfold mass at D
  unfold Gao.total
  linarith [R.extra]

end
end Gao
