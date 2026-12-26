import Condition
import Criterion
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Cap parametrization and endpoint theorems. -/

noncomputable section
namespace RecordLaw

variable {B m x a r z : ℝ} {t : ℕ} {L : Law}

theorem at_floor {h : ℝ → ℝ} (f : Floor h B) (hm : 0 < m) (hb : m ≤ B) :
    Attain h B t m (h m) L ↔ L = freeze t m := by
  refine ⟨fun w => floor_hull (reduce_tree f w), ?_⟩
  rintro rfl
  exact constant_tree ⟨hm, hb, le_rfl, (f m hm hb).le⟩ t

def growth (B m : ℝ) (n : ℕ) := (B / m) ^ (n : ℝ)⁻¹

theorem cap_growth (hm : 0 < m) (hb : m ≤ B) (ht : 0 < t) :
    1 ≤ growth B m t ∧ growth B m t ^ t * m = B := by
  have v := (one_le_div hm).mpr hb
  unfold growth
  constructor
  · exact Real.one_le_rpow v (by positivity)
  · rw [Real.rpow_inv_natCast_pow (zero_le_one.trans v) ht.ne', div_mul_cancel₀ _ hm.ne']

theorem arbitrary_cap (a0 : 0 < a) (ha : a < 1) (ht : 0 < t)
    (hm : 0 < m) (hb : m ≤ B) (low : a*m ≤ x) (high : x ≤ m) :
    let r := growth B m t
    Attain (floorRate a) B t m x (optimal a r m x t) ∧
    optimal a r m x t (peak m) = value a r m x t ∧
    ∀ K, Attain (floorRate a) B t m x K →
      K (peak m) ≤ value a r m x t ∧
      (K (peak m) = value a r m x t ↔ K = optimal a r m x t) := by
  obtain ⟨hr, eq⟩ := cap_growth hm hb ht
  have s : State (floorRate a) (growth B m t ^ t * m) m x :=
    ⟨hm, hb.trans eq.ge, low, high⟩
  obtain ⟨u, v⟩ := realize_max a0 ha hr s
  rw [eq] at u
  refine ⟨u, v, ?_⟩
  intro K w
  exact peak_frontier a0 ha hr s (by rwa [eq])

end RecordLaw
