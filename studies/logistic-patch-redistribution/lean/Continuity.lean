import Steady

/-! Continuity up to the boundary of the network cone. -/
open Finset Filter Topology
noncomputable section
namespace Patch
variable {I : Type*} [Fintype I] {H : Habitat I} {w : I → I → ℝ} {x : I → ℝ}

open Classical in
def state (H : Habitat I) (w : I → I → ℝ) :=
  if hw : Balanced w then (steady_exists H hw).choose else H.k

theorem state_spec (H : Habitat I) (hw : Balanced w) : Steady H w (state H w) := by
  rw [state,dite_eq_left hw]
  exact (steady_exists H hw).choose_spec

theorem scale_residual (hx : Steady H w x) (r : ℝ) (i : I) :
    growth H (fun j => r*x j) i - outflow w (fun j => r*x j) i =
      r * H.a i * x i ^ 2 * (1-r) := by
  have he : outflow w (fun j => r*x j) i = r * outflow w x i := by
    unfold outflow
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [he,← hx.eqn i]
  unfold growth
  ring

variable {W : ℝ → I → I → ℝ} {D : Set ℝ}

theorem out_cont (h : ∀ i j, ContinuousOn (fun t => W t i j) D)
    (x : I → ℝ) (i : I) : ContinuousOn (fun t => outflow (W t) x i) D :=
  continuousOn_finsetSum _ (fun j _ =>
    ((h i j).mul continuousOn_const).sub ((h j i).mul continuousOn_const))

theorem state_cont (H : Habitat I) (hb : ∀ t ∈ D, Balanced (W t))
    (h : ∀ i j, ContinuousOn (fun t => W t i j) D) (i : I) :
    ContinuousOn (fun t => state H (W t) i) D := by
  intro t ht
  let x := state H (W t)
  have hx : Steady H (W t) x := state_spec H (hb t ht)
  have hi := hx.pos i
  apply tendsto_order.mpr
  constructor
  · intro a ha
    change a < x i at ha
    obtain ⟨r,hr,hr'⟩ := exists_between (max_lt (div_lt_one hi |>.mpr ha) zero_lt_one)
    obtain ⟨har,hrp⟩ := max_lt_iff.mp hr
    let z := fun j => r * x j
    have hh : ∀ᶠ u in 𝓝[D] t, ∀ j, outflow (W u) z j < growth H z j := by
      apply eventually_all.mpr
      intro j
      have hlt : outflow (W t) z j < growth H z j := by
        rw [← sub_pos,scale_residual hx]
        exact mul_pos (mul_pos (mul_pos hrp (H.pa j)) (pow_pos (hx.pos j) _)) (sub_pos.mpr hr')
      exact Tendsto.eventually_lt_const hlt (out_cont h z j t ht)
    filter_upwards [self_mem_nhdsWithin,hh] with u hu hs
    have hw := hb u hu
    have hy := state_spec H hw
    exact ((div_lt_iff₀ hi).mp har).trans_le (comparison hw (x := z)
      (fun j => mul_pos hrp (hx.pos j)) hy.pos (fun j => (hs j).le) (fun j => (hy.eqn j).le) i)
  · intro a ha
    change x i < a at ha
    obtain ⟨r,hr,har⟩ := exists_between ((one_lt_div hi).mpr ha)
    have hrp := zero_lt_one.trans hr
    let z := fun j => r * x j
    have hh : ∀ᶠ u in 𝓝[D] t, ∀ j, growth H z j < outflow (W u) z j := by
      apply eventually_all.mpr
      intro j
      have hlt : growth H z j < outflow (W t) z j := by
        rw [← sub_neg,scale_residual hx]
        exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hrp (H.pa j)) (pow_pos (hx.pos j) _))
          (sub_neg.mpr hr)
      exact Tendsto.eventually_const_lt hlt (out_cont h z j t ht)
    filter_upwards [self_mem_nhdsWithin,hh] with u hu hs
    have hw := hb u hu
    have hy := state_spec H hw
    apply lt_of_le_of_lt _ ((lt_div_iff₀ hi).mp har)
    exact comparison hw hy.pos (y := z) (fun j => mul_pos hrp (hx.pos j))
      (fun j => (hy.eqn j).ge) (fun j => (hs j).le) i

/-- Strict positivity includes the irrelevant diagonal. It is free to set. -/
def Full (w : I → I → ℝ) := Reversible w ∧ ∀ i j, 0 < w i j

def pad (w : I → I → ℝ) (t : ℝ) (i j : I) := w i j + t

omit [Fintype I] in
theorem pad_rev (hw : Reversible w) {t : ℝ} (ht : 0 ≤ t) : Reversible (pad w t) :=
  ⟨fun i j => add_nonneg (hw.nn i j) ht, fun i j => by simp [pad,hw.symm i j]⟩

omit [Fintype I] in
theorem pad_full (hw : Reversible w) {t : ℝ} (ht : 0 < t) : Full (pad w t) :=
  ⟨pad_rev hw ht.le,fun i j => add_pos_of_nonneg_of_pos (hw.nn i j) ht⟩

def segment (w v : I → I → ℝ) (t : ℝ) (i j : I) := (1-t)*w i j + t*v i j

omit [Fintype I] in
theorem segment_full {v : I → I → ℝ} (hw : Full w) (hv : Full v)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : Full (segment w v t) := by
  have pos (i j : I) : 0 < segment w v t i j := by
    rcases ht.1.eq_or_lt with he|he
    · simpa [segment,← he] using hw.2 i j
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) (hw.2 i j).le) (mul_pos he (hv.2 i j))
  exact ⟨⟨fun i j => (pos i j).le,fun i j => by
    simp only [segment,hw.1.symm i j,hv.1.symm i j]⟩,pos⟩

theorem full_moves (hw : Full w) (hx : Steady H w x) {i j : I}
    (hk : H.k j < H.k i) : x ≠ H.k := by
  rintro rfl
  obtain ⟨k,_,h⟩ := exists_max_image univ H.k ⟨i,mem_univ i⟩
  have hp : 0 < outflow w H.k k := by
    have he (l : I) : w k l * H.k k - w l k * H.k l = w k l * (H.k k - H.k l) := by
      rw [hw.1.symm k l,mul_sub]
    apply sum_pos'
    · intro l _
      rw [he]
      exact mul_nonneg (hw.2 k l).le (sub_nonneg.mpr (h l (mem_univ _)))
    · refine ⟨j,mem_univ _,?_⟩
      rw [he]
      exact mul_pos (hw.2 k j) (sub_pos.mpr (hk.trans_le (h i (mem_univ _))))
  simp [← hx.eqn k,growth] at hp
end Patch
