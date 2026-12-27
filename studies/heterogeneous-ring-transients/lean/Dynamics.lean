import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Parallel transport in gap coordinates, lifted from a ring to the integer line. -/

noncomputable section
namespace Traffic

variable {s v : ℤ → ℝ} {c δ : ℝ} {n : ℕ}

def Cyclic (s : ℤ → ℝ) (n : ℕ) : Prop := ∀ i, s (i + n) = s i

def drift (s : ℤ → ℝ) (c : ℝ) (i : ℤ) : ℕ → ℝ
  | 0 => 0
  | k+1 => drift s c i k + (s (i + k) - c)

def Loop (s : ℤ → ℝ) (c : ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ i, drift s c i n = δ

def FloorSpeed (v : ℤ → ℝ) (c : ℝ) (n : ℕ) : Prop :=
  (∀ i, c ≤ v i) ∧ ∀ i, ∃ j : ℕ, j < n ∧ v (i + j) = c

theorem floor_periodic (hv : Cyclic v n) (h : ∀ i, c ≤ v i) {z : ℤ} (hz : v z = c)
    (hn : 0 < n) : FloorSpeed v c n := by
  refine ⟨h, fun i => ?_⟩
  have hp : 0 < (n : ℤ) := by omega
  have hl : ∀ q : ℤ, v (z + q*n) = c := by
    intro q
    induction q using Int.induction_on with
    | zero => simpa
    | succ q ih =>
      rw [show z + ((q : ℤ) + 1)*n = z + q*n + n by ring, hv]
      exact ih
    | pred q ih =>
      rw [← hv, show z + (-↑q - 1)*n + n = z + -↑q*n by ring]
      exact ih
  have h1 := Int.emod_nonneg (z - i) (ne_of_gt hp)
  have h2 := Int.emod_lt_of_pos (z - i) hp
  refine ⟨((z-i) % n).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg h1, Int.emod_def,
    show i + (z - i - (n : ℤ) * ((z-i)/n)) = z + -((z-i)/n) * n by ring]
  apply hl

theorem drift_add (s : ℤ → ℝ) (c : ℝ) (i : ℤ) (d k : ℕ) :
    drift s c i (d+k) = drift s c i d + drift s c (i+d) k := by
  induction k with
  | zero => simp [drift]
  | succ k ih => rw [← Nat.add_assoc, drift, ih, drift, Nat.cast_add, add_assoc i]; ring

theorem drift_step (s : ℤ → ℝ) (c : ℝ) (i : ℤ) (k : ℕ) :
    drift s c i (k+1) = drift s c (i+1) k + (s i - c) := by
  rw [Nat.add_comm, drift_add]
  simp [drift, add_comm]

theorem loop_iff (s : ℤ → ℝ) (c : ℝ) (n : ℕ) (δ : ℝ) :
    Loop s c n δ ↔ Cyclic s n ∧ drift s c 0 n = δ := by
  have step (i : ℤ) : drift s c i n + s (i+n) = drift s c (i+1) n + s i := by
    have h := drift_step s c i n
    rw [drift] at h
    linarith
  constructor
  · intro h
    exact ⟨fun i => by have a := step i; rw [h, h] at a; linarith, h 0⟩
  · rintro ⟨h, h0⟩ i
    have aux (j : ℤ) : drift s c (j+1) n = drift s c j n := by
      have a := step j
      rw [h] at a
      linarith
    induction i using Int.induction_on with
    | zero => exact h0
    | succ i ih => rw [aux, ih]
    | pred i ih => rw [← aux, sub_add_cancel, ih]

/-- Cumulative movement after subtracting the reference speed at each step. -/
def work (s v : ℤ → ℝ) (c : ℝ) : ℕ → ℤ → ℝ
  | 0, _ => 0
  | t+1, i => min (work s v c t i + (v i - c)) (work s v c t (i+1) + (s i - c))

def gap (s v : ℤ → ℝ) (c : ℝ) (t : ℕ) (i : ℤ) : ℝ :=
  s i + work s v c t (i+1) - work s v c t i

theorem gap_zero (s v : ℤ → ℝ) (c : ℝ) (i : ℤ) : gap s v c 0 i = s i := by
  simp [gap, work]

theorem movement (s v : ℤ → ℝ) (c : ℝ) (t : ℕ) (i : ℤ) :
    work s v c (t+1) i = work s v c t i + (min (v i) (gap s v c t i) - c) := by
  rw [work, gap, ← min_sub_sub_right, ← min_add_add_left]
  congr 1
  ring

theorem parallel (s v : ℤ → ℝ) (c : ℝ) (t : ℕ) (i : ℤ) :
    gap s v c (t+1) i = gap s v c t i - min (v i) (gap s v c t i) +
      min (v (i+1)) (gap s v c t (i+1)) := by
  rw [gap, movement, movement]
  unfold gap
  ring

theorem gap_nonneg (hs : ∀ i, 0 ≤ s i) (hv : ∀ i, 0 ≤ v i) (c : ℝ) (t : ℕ) :
    ∀ i, 0 ≤ gap s v c t i := by
  induction t with
  | zero => simpa only [gap_zero] using hs
  | succ t ih =>
    intro i
    rw [parallel]
    exact add_nonneg (sub_nonneg.mpr (min_le_right _ _)) (le_min (hv _) (ih _))

theorem gap_cyclic (hs : Cyclic s n) (hv : Cyclic v n) (c : ℝ) (t : ℕ) :
    Cyclic (gap s v c t) n := by
  induction t with
  | zero => intro i; simpa only [gap_zero] using hs i
  | succ t ih =>
    intro i
    rw [parallel, parallel, ih, hv, show i + (n : ℤ) + 1 = i + 1 + n by omega, ih, hv]

end Traffic
