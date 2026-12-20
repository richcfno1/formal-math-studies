import Model

namespace Balance

open Finset
open scoped Classical
noncomputable section

/-- A binary mechanical word paced by a real y. A counts rare ticks.
The phase stays in the half-open interval [0,y). -/
structure Clock where
  y : ℝ
  large : 4 ≤ y

namespace Clock

variable (c : Clock)

theorem pos : 0 < c.y := by linarith [c.large]

def A (i : ℕ) := ⌊(i : ℝ)/c.y⌋₊
def B (i : ℕ) := i - c.A i
def phase (i : ℕ) : ℝ := i - c.y * c.A i

theorem phase_bounds (i : ℕ) : 0 ≤ c.phase i ∧ c.phase i < c.y := by
  have h := (le_div_iff₀ c.pos).mp (Nat.floor_le
    (show 0 ≤ (i : ℝ) / c.y from div_nonneg (by positivity) c.pos.le))
  have u := (div_lt_iff₀ c.pos).mp (Nat.lt_floor_add_one ((i : ℝ)/c.y))
  unfold phase A
  constructor <;> nlinarith

theorem AB (i : ℕ) : c.A i + c.B i = i := by
  have : (c.A i : ℝ) ≤ i := by
    have h := (c.phase_bounds i).1
    unfold phase at h
    nlinarith [c.large]
  unfold B
  exact Nat.add_sub_of_le (by exact_mod_cast this)

theorem a_mono : Monotone c.A := by
  intro i j h
  exact Nat.floor_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) c.pos.le)

theorem rise (i p : ℕ) : c.A (i+p) ≤ c.A i + p := by
  by_contra! bad
  have e : (c.A i : ℝ) + p + 1 ≤ c.A (i+p) := by exact_mod_cast bad
  have h := (c.phase_bounds (i+p)).1
  have u := (c.phase_bounds i).2
  unfold phase at h u
  push_cast at h
  nlinarith [mul_le_mul_of_nonneg_left e c.pos.le, c.large]

theorem b_mono : Monotone c.B := by
  intro i j h
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le h
  have := c.rise i p
  have := c.AB i
  have := c.AB (i+p)
  omega

def tick (i : ℕ) : Prop := c.A (i+1) = c.A i + 1

theorem step (i : ℕ) :
    (c.tick i ∧ c.B (i+1) = c.B i) ∨
    (¬ c.tick i ∧ c.A (i+1) = c.A i ∧ c.B (i+1) = c.B i + 1) := by
  unfold tick
  have := c.rise i 1
  have := c.a_mono (show i ≤ i+1 by omega)
  have := c.AB i
  have := c.AB (i+1)
  omega

def da (i p : ℕ) := c.A (i+p) - c.A i
def db (i p : ℕ) := c.B (i+p) - c.B i

theorem da_add (i p : ℕ) : c.A i + c.da i p = c.A (i+p) :=
  Nat.add_sub_of_le (c.a_mono (Nat.le_add_right _ _))

theorem db_add (i p : ℕ) : c.B i + c.db i p = c.B (i+p) :=
  Nat.add_sub_of_le (c.b_mono (Nat.le_add_right _ _))

theorem da_db (i p : ℕ) : c.da i p + c.db i p = p := by
  have := c.da_add i p
  have := c.db_add i p
  have := c.AB i
  have := c.AB (i+p)
  omega

theorem phase_add (i p : ℕ) :
    c.phase (i+p) = c.phase i + (p - c.da i p * c.y) := by
  unfold phase
  rw [← c.da_add]
  push_cast
  ring

theorem span (i p : ℕ) : |(p : ℝ) - c.da i p * c.y| < c.y := by
  obtain ⟨a,b⟩ := c.phase_bounds i
  obtain ⟨e,f⟩ := c.phase_bounds (i+p)
  rw [c.phase_add] at e f
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem near (i j p : ℕ) : c.da i p ≤ c.da j p + 1 := by
  by_contra! bad
  have e : (c.da j p : ℝ)+1+1 ≤ c.da i p := by exact_mod_cast bad
  linarith [mul_le_mul_of_nonneg_right e c.pos.le, (abs_lt.mp (c.span i p)).1,
    (abs_lt.mp (c.span j p)).2]

theorem no_two (i r : ℕ) (h : r ≤ 4) : c.da i r ≤ 1 := by
  by_contra! bad
  have e : (2 : ℝ) ≤ c.da i r := by exact_mod_cast bad
  have h' : (r : ℝ) ≤ 4 := by exact_mod_cast h
  nlinarith [c.large, (abs_lt.mp (c.span i r)).1]

theorem tick_band {i : ℕ} (h : c.tick i) : c.y - 1 ≤ c.phase i := by
  have h' : c.da i 1 = 1 := Nat.add_left_cancel ((c.da_add i 1).trans h)
  have z := (c.phase_bounds (i+1)).1
  rw [c.phase_add,h'] at z
  push_cast at z
  linarith

end Clock

end
end Balance
