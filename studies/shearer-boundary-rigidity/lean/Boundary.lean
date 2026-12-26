import Angular
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

/-!
# The positive boundary on a weighted ray

Take the pointwise minimum over all induced subgraphs and pass to a
zero of this continuous real function. Connectivity forces every proper
induced subgraph to have strictly positive value there.
-/

open Finset
open scoped Classical
noncomputable section
namespace Shearer

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : V → ℝ}

theorem ray_continuous (G : SimpleGraph V) (w : V → ℝ) (S : Finset V) :
    Continuous (fun b : ℝ => Z G (fun i => b * w i) S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | ⟨u, hu⟩
    · simp only [h, Z_empty]
      exact continuous_const
    have hin := erase_ssubset hu
    have haw := Finset.ssubset_of_subset_of_ssubset (away_sub G (S.erase u) u) hin
    have h := (ih _ hin).sub ((continuous_id.mul (continuous_const (y := w u))).mul
      (ih _ haw))
    change Continuous (fun b : ℝ => Z G (fun i => b * w i) (S.erase u) -
      (b * w u) * Z G (fun i => b * w i) (away G (S.erase u) u)) at h
    have he (b : ℝ) := Z_insert G (fun i => b * w i) (notMem_erase u S)
    simp only [insert_erase hu] at he
    simpa only [← he] using h

theorem ray_at_zero (G : SimpleGraph V) (w : V → ℝ) (S : Finset V) :
    Z G (fun i => 0 * w i) S = 1 := by
  induction S using Finset.induction_on with
  | empty => exact Z_empty _ _
  | insert u S hu ih =>
    rw [Z_insert G _ hu]
    simpa only [zero_mul, sub_zero] using ih

theorem singleton_eval (G : SimpleGraph V) (p : V → ℝ) (u : V) :
    Z G p {u} = 1 - p u := by
  have h := Z_insert G p (notMem_empty u)
  simpa [Z_empty, away] using h

variable [Fintype V]

def Boundary (G : SimpleGraph V) (p : V → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ Z G p univ = 0 ∧ (∀ T : Finset V, T ≠ univ → 0 < Z G p T)

theorem boundary_crossing (hc : G.Connected) {S : Finset V}
    (hs : S.Nonempty) (hne : S ≠ univ) : ∃ v ∉ S, ∃ i ∈ S, G.Adj v i := by
  by_contra h
  apply hne
  obtain ⟨i, hi⟩ := hs
  refine eq_univ_of_forall fun v => ?_
  have hr := hc.preconnected i v
  rw [SimpleGraph.reachable_eq_reflTransGen] at hr
  induction hr with
  | refl => exact hi
  | @tail j k _ hjk hj =>
    by_contra hk
    exact h ⟨k, hk, j, hj, hjk.symm⟩

theorem proper_positive (hc : G.Connected) (hp : ∀ i, 0 < p i)
    (hn : Closed G p univ) (S : Finset V) (hne : S ≠ univ) : 0 < Z G p S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hs
    · rw [he, Z_empty]
      exact zero_lt_one
    obtain ⟨v, hv, i, hi, hadj⟩ := boundary_crossing hc hs hne
    have haw : away G S v ⊂ S :=
      (ssubset_iff_of_subset (away_sub G S v)).mpr
        ⟨i, hi, fun h => (mem_filter.mp h).2 hadj⟩
    have hpos := ih _ haw (ssubset_univ_iff.mp
      (Finset.ssubset_of_ssubset_of_subset haw (subset_univ S)))
    have hins := hn _ (subset_univ (insert v S))
    rw [Z_insert G _ hv] at hins
    exact lt_of_lt_of_le (mul_pos (hp v) hpos) (sub_nonneg.mp hins)

/-- Each strictly positive ray meets the boundary on a connected graph. -/
theorem boundary_exists (hc : G.Connected) {w : V → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ b : ℝ, 0 < b ∧ Boundary G (fun i => b * w i) := by
  let f (T : Finset V) (b : ℝ) := Z G (fun i => b * w i) T
  let m (b : ℝ) := univ.powerset.inf' (powerset_nonempty (univ : Finset V)) (fun T => f T b)
  have hm : Continuous m := Continuous.finset_inf'_apply (f := f) _
    (fun T _ => ray_continuous G w T)
  have h0 : m 0 = 1 := inf'_eq_of_forall _ _ (fun T _ => ray_at_zero G w T)
  obtain ⟨i⟩ := hc.nonempty
  have hi : m (w i)⁻¹ ≤ 0 := by
    refine le_trans (inf'_le (fun T => f T (w i)⁻¹) (mem_powerset.mpr (subset_univ {i}))) ?_
    unfold f
    rw [singleton_eval, inv_mul_cancel₀ (hw i).ne', sub_self]
  obtain ⟨b, hb, hm0⟩ := intermediate_value_Icc' (inv_nonneg.mpr (hw i).le)
    hm.continuousOn (show (0 : ℝ) ∈ Set.Icc (m (w i)⁻¹) (m 0) from ⟨hi, h0.ge.trans' zero_le_one⟩)
  have hb0 : 0 < b := by
    refine lt_of_le_of_ne hb.1 ?_
    intro he
    rw [← he, h0] at hm0
    exact one_ne_zero hm0
  have hp : ∀ j, 0 < b * w j := fun j => mul_pos hb0 (hw j)
  have hclosed : Closed G (fun j => b * w j) univ := by
    intro T hT
    exact hm0.ge.trans (inf'_le (fun A => f A b) (mem_powerset.mpr hT))
  refine ⟨b, hb0, hp, ?_, proper_positive hc hp hclosed⟩
  obtain ⟨T, hT, he⟩ := exists_mem_eq_inf' (powerset_nonempty (univ : Finset V)) (fun A => f A b)
  exact le_antisymm ((Z_anti (fun j => (hp j).le) hclosed (mem_powerset.mp hT)).trans
    (he.symm.trans hm0).le) (hclosed _ Subset.rfl)

theorem boundary_unit (hb : Boundary G p) (i : V) : p i ≤ 1 := by
  have hs : 0 ≤ Z G p {i} := by
    by_cases he : {i} = (univ : Finset V)
    · rw [he, hb.2.1]
    exact (hb.2.2 _ he).le
  rw [singleton_eval] at hs
  exact sub_nonneg.mp hs

theorem boundary_interior (hb : Boundary G p) (i : V) :
    Interior G p (univ.erase i) := by
  intro S hS
  exact hb.2.2 S (ssubset_univ_iff.mp
    (Finset.ssubset_of_subset_of_ssubset hS (erase_ssubset (mem_univ i))))

variable {z : V → ℂ}

/-- Each coordinate is stable to order one half in the residual.
The bound uses the actual one-vertex deletion value. -/
theorem boundary_stability (hb : Boundary G p) (hz : ∀ i, ‖z i‖ ≤ p i) (i : V) :
    ‖z i - (p i : ℂ)‖ ^ 2 * Z G p (univ.erase i) ≤ 2 * p i * ‖Z G z univ‖ := by
  have hl := phase_norm (fun j => (hb.1 j).le) hz (notMem_erase i univ) (boundary_interior hb i)
  rw [insert_erase (mem_univ i), hb.2.1, zero_add] at hl
  have hs : ‖z i - (p i : ℂ)‖ ^ 2 ≤ 2 * p i * (p i - (z i).re) := by
    have ha := pow_le_pow_left₀ (norm_nonneg _) (hz i) 2
    rw [Complex.sq_norm, Complex.normSq_apply] at ha
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linarith only [ha]
  refine le_trans (mul_le_mul_of_nonneg_right hs
    (boundary_interior hb i _ Subset.rfl).le) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) (hb.1 i).le)

/-- The closed polydisc at a positive boundary point has a unique zero. -/
theorem boundary_unique (hb : Boundary G p) (hz : ∀ i, ‖z i‖ ≤ p i)
    (hz0 : Z G z univ = 0) : z = fun i => (p i : ℂ) := by
  funext i
  have hs := boundary_stability hb hz i
  rw [hz0, norm_zero, mul_zero] at hs
  have he := nonpos_of_mul_nonpos_left hs (boundary_interior hb i _ Subset.rfl)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))))

end Shearer
