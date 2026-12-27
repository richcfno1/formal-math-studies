import ResponseFacts

/-! Removal of the two endpoint poles makes the gap crossing argument
a direct application of the intermediate value theorem on a compact interval. -/

noncomputable section
namespace Prony
open Finset

variable {n : ℕ} {L U t : ℝ} {m : ℕ → ℝ} {x a : Fin n → ℝ}

/-- The two endpoint terms extend after multiplying by the positive gap factors. -/
lemma cancel_gap {u v z : ℝ} (hu : u < z) (hv : z < v) (w r g t c : ℝ) :
    (t + z) * (r * (z - u) - w * (v - z) + (z - u) * (v - z) * g)
      - c * ((z - u) * (v - z)) =
    (z - u) * (v - z) * ((t + z) * (w / (u - z) + (r / (v - z) + g)) - c) := by
  have h₁ := (sub_neg.mpr hu).ne
  have h₂ := (sub_pos.mpr hv).ne'
  field_simp
  ring

/-- A sum of simple poles with positive weights takes every real value
after multiplication by `t + z` on a gap where this prefactor stays positive. -/
lemma gap_ivt (hx : StrictMono x) {w : Fin n → ℝ} (hw : ∀ k, 0 < w k)
    {i j : Fin n} (hij : i.val + 1 = j.val) (ht : 0 < t + x i) (c : ℝ) :
    ∃ z ∈ Set.Ioo (x i) (x j), (t + z) * (∑ k, w k / (x k - z)) = c := by
  have hlt : i < j := by omega
  have h := hx hlt
  let s := (univ.erase i).erase j
  let g (z : ℝ) := ∑ k ∈ s, w k / (x k - z)
  have hg : ContinuousOn g (Set.Icc (x i) (x j)) := by
    refine continuousOn_finsetSum (f := fun k z => w k / (x k - z)) s ?_
    intro k hk
    obtain ⟨hkj, hki, _⟩ := show k ≠ j ∧ k ≠ i ∧ k ∈ univ by
      simpa only [s, mem_erase] using hk
    apply ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
    intro z hz
    apply sub_ne_zero.mpr
    by_cases hki' : k < i
    · exact ((hx hki').trans_le hz.1).ne
    · exact (hz.2.trans_lt (hx (by omega : j < k))).ne'
  let F (z : ℝ) := (t + z) * (w j * (z - x i) - w i * (x j - z)
      + (z - x i) * (x j - z) * g z) - c * ((z - x i) * (x j - z))
  have hf : ContinuousOn F (Set.Icc (x i) (x j)) := by
    unfold F
    fun_prop
  have hl : F (x i) < 0 := by
    simp only [F, sub_self, mul_zero, zero_mul, add_zero, sub_zero, zero_sub]
    exact mul_neg_of_pos_of_neg ht (neg_neg_of_pos (mul_pos (hw i) (sub_pos.mpr h)))
  have hr : 0 < F (x j) := by
    simp only [F, sub_self, mul_zero, zero_mul, add_zero, sub_zero]
    exact mul_pos (ht.trans (add_lt_add_right h t)) (mul_pos (hw j) (sub_pos.mpr h))
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc h.le hf (show 0 ∈ Set.Icc (F (x i)) (F (x j))
    from ⟨hl.le, hr.le⟩)
  have hzi : x i < z := hz.1.lt_of_ne (fun e => hl.ne ((congrArg F e).trans he))
  have hzj : z < x j := hz.2.lt_of_ne (fun e => hr.ne (he.symm.trans (congrArg F e)))
  refine ⟨z, ⟨hzi, hzj⟩, ?_⟩
  rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hlt.ne', mem_univ j⟩)]
  unfold F at he
  rw [cancel_gap hzi hzj] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_pos (sub_pos.mpr hzi) (sub_pos.mpr hzj)).ne')

/-- The response attains every prescribed real value strictly inside
each adjacent-node gap. Its values at the poles themselves are irrelevant. -/
theorem crossing (hL : 0 ≤ L) (hx : Rule L U m x a) (ht : 0 ≤ t)
    {i j : Fin n} (hij : i.val + 1 = j.val) (c : ℝ) :
    ∃ z ∈ Set.Ioo (x i) (x j), response x a t z = c := by
  let w (k : Fin n) := (outside x k t)^2 / a k
  have hw (k : Fin n) : 0 < w k :=
    div_pos (sq_pos_of_ne_zero (outside_ne hL hx ht k)) (hx.mass k)
  obtain ⟨z, hz, hc⟩ := gap_ivt hx.mono hw hij
    (add_pos_of_nonneg_of_pos ht (hL.trans_lt (hx.left i))) c
  refine ⟨z, hz, ?_⟩
  rw [response, kernel, ← hc]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_comm (x k - z), div_mul_eq_div_div]

end Prony
