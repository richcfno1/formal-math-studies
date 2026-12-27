import Crossing
import Reach

/-! Classification of the targets with no minimizing interior rule. -/

noncomputable section
namespace Prony
open Finset

variable {n : ℕ} {x a v : Fin n → ℝ} {m p q : ℕ → ℝ} {L U : ℝ}

variable {t : ℝ} {i j : Fin n}

/-- Nonattainment is a closed condition relative to each open gap. -/
theorem no_best_iff (hL : 0 ≤ L) (hx : Rule L U m x a) (ht : 0 ≤ t)
    (hij : i.val + 1 = j.val) {l r : ℝ}
    (hl : l ∈ Set.Ioo (x i) (x j)) (hr : r ∈ Set.Ioo (x i) (x j))
    (hl' : response x a t l = response x a t U)
    (hr' : response x a t r = response x a t L)
    {z : ℝ} (hz : z ∈ Set.Ioo (x i) (x j)) :
    (¬ ∃ e, Best n L U m (fun k => t^k) z e) ↔ z ∈ Set.Icc l r := by
  have mono := resp_strict hL hx ht hij
  have h (e : ℝ) := attainment (e := e) (Nat.zero_lt_of_lt i.isLt) hL hx ht (gap_ne hx hij hz)
  simp only [h, exists_and_left, exists_eq, and_true, not_or, not_lt, Set.mem_Icc]
  rw [← hl', ← hr', mono.le_iff_le hl hz, mono.le_iff_le hz hr]

/-- Each open gap contains one nondegenerate closed interval of targets
that are feasible at a finite error but have no nearest positive interior rule.
Its two endpoints are specified by scalar equations. -/
theorem gap_classification (hL : 0 ≤ L) (hx : Rule L U m x a)
    (ht : 0 < t) (hij : i.val + 1 = j.val) :
    ∃ l r, x i < l ∧ l < r ∧ r < x j ∧
      response x a t l = response x a t U ∧ response x a t r = response x a t L ∧
      ∀ z ∈ Set.Ioo (x i) (x j),
        (∃ e : ℝ, 0 ≤ e ∧ Hit n L U m (scaled e (fun k => t^k)) z) ∧
        ((¬ ∃ e, Best n L U m (fun k => t^k) z e) ↔ z ∈ Set.Icc l r) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  obtain ⟨l, hl, hle⟩ := crossing hL hx ht.le hij (response x a t U)
  obtain ⟨r, hr, hre⟩ := crossing hL hx ht.le hij (response x a t L)
  have hr₀ : 0 < response x a t L := by
    apply mul_pos (add_pos_of_pos_of_nonneg ht hL)
    apply sum_pos _ ⟨i, mem_univ _⟩
    exact fun k _ => div_pos (sq_pos_of_ne_zero (outside_ne hL hx ht.le k))
      (mul_pos (sub_pos.mpr (hx.left k)) (hx.mass k))
  have hlr : l < r := by
    rw [← (resp_strict hL hx ht.le hij).lt_iff_lt hl hr, hle, hre]
    exact (response_endpoints hn hL hx ht.le).2.trans_lt hr₀
  refine ⟨l, r, hl.1, hlr, hr.2, hle, hre, fun z hz => ?_⟩
  exact ⟨reachable hn ⟨(hx.left i).trans hz.1, hz.2.trans (hx.right j)⟩ ht,
    no_best_iff hL hx ht.le hij hl hr hle hre hz⟩

end Prony
