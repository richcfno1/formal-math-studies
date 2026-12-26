import Loss

/-! The endpoint term, stability estimate and rigidity. -/

noncomputable section
namespace RecordLaw

variable {B m x a r z : ℝ} {t : ℕ} {L : Law}

theorem log_budget (a0 : 0 < a) (ha : a < 1) (hr : 1 ≤ r) (hm : 0 < m)
    (hb : m ≤ B) {p} (v : Plan B m p) :
    slope a r * (deviation r m p + Real.log (r^p.length * m / peak m p)) ≤
      Real.log (cost a m p) - Real.log (baseCost a r ^ p.length) := by
  have r0 := zero_lt_one.trans_le hr
  have q := base_pos ha hr
  induction p generalizing m with
  | nil => simp [deviation, peak, cost, div_self hm.ne']
  | cons z p ih =>
    obtain ⟨lo, hi, vp⟩ := v
    have z0 := hm.trans_le lo
    have last := z0.trans_le (peak_range hi vp).1
    have e := ih z0 hi vp
    have u := local_loss a0 ha hr hm lo
    unfold loss at u
    have prod : r^(p.length+1) * m / peak z p =
        (r*m/z) * (r^p.length * z / peak z p) := by
      rw [pow_succ]
      field_simp
    rw [List.length_cons, peak, prod, Real.log_mul (div_pos (mul_pos r0 hm) z0).ne'
        (div_pos (mul_pos (pow_pos r0 _) z0) last).ne', deviation, cost,
        Real.log_mul (factor_pos ha hm lo).ne' (cost_pos ha z0 vp).ne', pow_succ (baseCost a r),
        Real.log_mul (pow_pos q _).ne' q.ne']
    linarith

def penalty (a r m : ℝ) (p : List ℝ) :=
  slope a r * (deviation r m p + Real.log (r^p.length * m / peak m p))

theorem budget (a0 : 0 < a) (ha : a < 1) (hr : 1 ≤ r) (hm : 0 < m) (hb : m ≤ B)
    {p} (v : Plan B m p) :
    baseCost a r ^ p.length * (1 + penalty a r m p) ≤ cost a m p := by
  have q := pow_pos (base_pos ha hr) p.length
  have c := cost_pos ha hm v
  have e := Real.log_le_sub_one_of_pos (div_pos c q)
  rw [Real.log_div c.ne' q.ne'] at e
  rw [mul_comm, ← le_div_iff₀ q]
  unfold penalty
  linarith [log_budget a0 ha hr hm hb v]

theorem penalty_lower (a0 : 0 < a) (ha : a < 1) (hr : 1 ≤ r)
    (hm : 0 < m) (hb : m ≤ B) {p} (v : Plan B m p) (cap : B ≤ r^p.length * m) :
    slope a r * deviation r m p ≤ penalty a r m p := by
  obtain ⟨l, u⟩ := peak_range hb v
  have e := Real.log_nonneg ((one_le_div (hm.trans_le l)).mpr (u.trans cap))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right e) (slope_pos a0 ha hr).le

theorem least_cost (a0 : 0 < a) (ha : a < 1) (hr : 1 ≤ r) (hm : 0 < m)
    (hb : m ≤ B) {p} (v : Plan B m p) (cap : B ≤ r^p.length * m) :
    baseCost a r ^ p.length ≤ cost a m p ∧
      (cost a m p = baseCost a r ^ p.length → p = geometric r m p.length) := by
  have d := penalty_lower a0 ha hr hm hb v cap
  have j := budget a0 ha hr hm hb v
  have q := pow_pos (base_pos ha hr) p.length
  have k := slope_pos a0 ha hr
  have l := deviation_nonneg r m p
  have b := (mul_nonneg k.le l).trans d
  constructor
  · exact (le_mul_of_one_le_right q.le (le_add_of_nonneg_right b)).trans j
  intro e
  rw [e] at j
  have u := (mul_le_iff_le_one_right q).mp j
  have w : slope a r * deviation r m p ≤ 0 := by linarith
  exact deviation_zero hr hm v (le_antisymm (nonpos_of_mul_nonpos_right w k) l)

end RecordLaw
