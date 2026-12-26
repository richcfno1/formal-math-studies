import Geometric

/-! A sharp expectation theorem, rigidity of the record law and observable stability. -/

noncomputable section
namespace RecordLaw

variable {B m x a r z : ℝ} {t : ℕ} {L : Law}

theorem plan_peak (a0 : 0 < a) (ha : a < 1) (hr : 1 ≤ r)
    (s : State (floorRate a) (r^t * m) m x) (hx : a*m < x)
    {p} (len : List.length p = t) (v : Plan (r^t*m) m p) :
    ladder (floorRate a) m x p (peak m) ≤ value a r m x t ∧
      (ladder (floorRate a) m x p (peak m) = value a r m x t → p = geometric r m t) := by
  subst t
  have prod := peak_product ha s.1 x v
  obtain ⟨l, eq⟩ := least_cost a0 ha hr s.1 s.2.1 v le_rfl
  have h := sub_pos.mpr hx
  unfold value
  constructor
  · rw [le_div_iff₀ a0]
    linarith [mul_le_mul_of_nonneg_left l h.le]
  intro e
  rw [eq_div_iff a0.ne'] at e
  apply eq
  apply mul_left_cancel₀ h.ne'
  linarith

theorem peak_frontier (a0 : 0 < a) (ha : a < 1) (hr : 1 ≤ r)
    (s : State (floorRate a) (r^t * m) m x) (w : Attain (floorRate a) (r^t*m) t m x L) :
    L (peak m) ≤ value a r m x t ∧
      (L (peak m) = value a r m x t ↔ L = optimal a r m x t) := by
  have best := realize_max a0 ha hr s
  have f := rate_floor ha (r^t * m)
  have u : L (peak m) ≤ value a r m x t ∧
      (L (peak m) = value a r m x t → L = optimal a r m x t) := by
    rcases s.2.2.1.eq_or_lt with e|hx
    · have e1 := reduce_tree f w
      have e2 := reduce_tree f best.1
      rw [← e] at e1
      have e3 : optimal a r m x t = freeze t m := by
        rw [← e] at e2 ⊢
        exact floor_hull e2
      have j : L = optimal a r m x t := (floor_hull e1).trans e3.symm
      exact ⟨(congrFun j _).le.trans best.2.le, fun _ => j⟩
    refine unique_max ?_ (reduce_tree f w)
    rintro _ ⟨p, len, vp, rfl⟩
    obtain ⟨u, k⟩ := plan_peak a0 ha hr s hx len vp
    exact ⟨u, fun e => congrArg (ladder (floorRate a) m x) (k e)⟩
  exact ⟨u.1, u.2, fun e => (congrFun e _).trans best.2⟩

theorem plan_stability (a0 : 0 < a) (ha : a < 1) (hr : 1 ≤ r)
    (s : State (floorRate a) (r^t * m) m x) {p} (len : List.length p = t)
    (v : Plan (r^t*m) m p) :
    (x-a*m) * baseCost a r ^ t * penalty a r m p ≤
      a * (value a r m x t - ladder (floorRate a) m x p (peak m)) := by
  subst t
  have d := mul_le_mul_of_nonneg_left (budget a0 ha hr s.1 s.2.1 v)
    (sub_nonneg.mpr (show a*m ≤ x from s.2.2.1))
  unfold value
  rw [mul_sub, mul_div_cancel₀ _ a0.ne']
  linarith [peak_product ha s.1 x v]

/-- The expectation of the penalty can be recovered from the record law alone. -/
theorem stability (a0 : 0 < a) (ha : a < 1) (hr : 1 ≤ r)
    (s : State (floorRate a) (r^t * m) m x) (hx : a*m < x)
    (w : Attain (floorRate a) (r^t*m) t m x L) :
    (x-a*m) * baseCost a r ^ t * decode (floorRate a) m x L (penalty a r m) ≤
      a * (value a r m x t - L (peak m)) := by
  let c := (x-a*m) * baseCost a r ^ t
  let D := inverse (floorRate a) m x (penalty a r m)
  let S := {K : Law | c * K D ≤ a * (value a r m x t - K (peak m))}
  have cv : Convex ℝ S := by
    intro A ha C hc u v hu hv huv
    simp only [S, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hc ⊢
    linarith only [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hc hv,
      congrArg (fun z => a * value a r m x t * z) huv]
  have f := rate_floor ha (r^t*m)
  refine convexHull_min ?_ cv (reduce_tree f w)
  rintro _ ⟨p, len, vp, rfl⟩
  change c * decode (floorRate a) m x (ladder (floorRate a) m x p) (penalty a r m) ≤ _
  rw [inverse_ladder f s hx vp]
  exact plan_stability a0 ha hr s len vp

end RecordLaw
