import Product

/-! The extremal schedule reaches the cap in equal logarithmic increments. -/

noncomputable section
namespace RecordLaw

variable {B m x a r z : ℝ} {t : ℕ} {L : Law}

theorem geometric_length (r m : ℝ) (n : ℕ) : (geometric r m n).length = n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [geometric, List.length_cons, ih]

theorem geometric_peak (r m : ℝ) (n : ℕ) : peak m (geometric r m n) = r^n * m := by
  induction n generalizing m with
  | zero => simp [geometric, peak]
  | succ n ih => rw [geometric, peak, ih, pow_succ, mul_assoc]

theorem geometric_rising (hr : 1 < r) (hm : 0 < m) (n : ℕ) :
    Rising m (geometric r m n) := by
  induction n generalizing m with
  | zero => trivial
  | succ n ih =>
    have e := lt_mul_of_one_lt_left hm hr
    rw [geometric]
    exact ⟨e, ih (hm.trans e)⟩

theorem geometric_plan (hr : 1 ≤ r) (hm : 0 < m) (n : ℕ) :
    Plan (r^n * m) m (geometric r m n) := by
  induction n generalizing m with
  | zero => trivial
  | succ n ih =>
    have l := le_mul_of_one_le_left hm.le hr
    have u := hm.trans_le l
    rw [geometric, pow_succ, mul_assoc]
    exact ⟨l, le_mul_of_one_le_left u.le (one_le_pow₀ hr), ih u⟩

theorem geometric_cost (hm : 0 < m) (hr : 1 ≤ r) (a : ℝ) (n : ℕ) :
    cost a m (geometric r m n) = baseCost a r ^ n := by
  induction n generalizing m with
  | zero => simp [geometric, cost]
  | succ n ih =>
    rw [geometric, cost, ih (mul_pos (zero_lt_one.trans_le hr) hm), pow_succ', factor,
      ← sub_mul, ← mul_assoc, mul_div_mul_right _ _ hm.ne']
    rfl

def optimal (a r m x : ℝ) (n : ℕ) : Law :=
  ladder (floorRate a) m x (geometric r m n)

def value (a r m x : ℝ) (n : ℕ) :=
  (x - (x-a*m) * baseCost a r ^ n) / a

theorem realize_max (a0 : 0 < a) (ha : a < 1) (hr : 1 ≤ r)
    (s : State (floorRate a) (r^t * m) m x) :
    Attain (floorRate a) (r^t*m) t m x (optimal a r m x t) ∧
      optimal a r m x t (peak m) = value a r m x t := by
  have v := geometric_plan hr s.1 t
  have w := ladder_tree (rate_floor ha _) s v
  rw [geometric_length] at w
  refine ⟨w, ?_⟩
  have e := peak_product ha s.1 x v
  rw [geometric_cost s.1 hr] at e
  unfold optimal value
  field_simp
  linarith

end RecordLaw
