import Stationary
import SharpRotation

/-! A family realizing the full drift-dependent delay at every ring size. -/

noncomputable section
namespace Traffic

variable {n t : ℕ} {δ ε : ℝ}

def spike (n : ℕ) (δ : ℝ) (i : ℤ) : ℝ :=
  if (i+1) % n = 0 then 1+δ else 1

def bottleneck (n : ℕ) (ε : ℝ) (i : ℤ) : ℝ :=
  if i % n = 0 then 1 else 1+ε

theorem spike_cyclic (n : ℕ) (δ : ℝ) : Cyclic (spike n δ) n := by
  intro i
  unfold spike
  rw [show i+n+1 = i+1+n by omega, wrap_mod]

theorem spike_nonneg (h : 0 ≤ δ) (n : ℕ) (i : ℤ) : 1 ≤ spike n δ i := by
  unfold spike
  split <;> linarith

theorem bottle_cyclic (n : ℕ) (ε : ℝ) : Cyclic (bottleneck n ε) n := by
  intro i
  unfold bottleneck
  rw [wrap_mod]

theorem bottle_floor (hn : 0 < n) (he : 0 ≤ ε) : FloorSpeed (bottleneck n ε) 1 n := by
  apply floor_periodic (bottle_cyclic n ε) _ (z := 0) _ hn
  · intro i
    unfold bottleneck
    split <;> linarith
  · simp [bottleneck]

theorem bottle_sep (n : ℕ) (ε : ℝ) : Separated (bottleneck n ε) 1 ε := by
  intro i
  unfold bottleneck
  split
  · exact Or.inl rfl
  · right; linarith

theorem before_spike (δ : ℝ) {d : ℕ} (h : d+1 < n) : drift (spike n δ) 1 1 d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [drift, ih (by omega), spike, Int.emod_eq_of_lt (by omega) (by omega),
      ite_eq_right (by omega)]
    ring

theorem at_spike (hn : 2 ≤ n) (δ : ℝ) : drift (spike n δ) 1 1 (n-1) = δ := by
  rw [show n-1 = n-2+1 by omega, drift, before_spike _ (by omega), spike,
    show (1 : ℤ)+((n-2 : ℕ) : ℤ)+1 = n by omega, Int.emod_self, ite_eq_left rfl]
  ring

theorem spike_loop (hn : 2 ≤ n) (δ : ℝ) : Loop (spike n δ) 1 n δ := by
  refine (loop_iff _ _ _ _).mpr ⟨spike_cyclic _ _, ?_⟩
  have h := drift_step (spike n δ) 1 0 (n-1)
  rw [Nat.sub_add_cancel (by omega), zero_add, at_spike hn, spike,
    Int.emod_eq_of_lt (by omega) (by omega), ite_eq_right (by omega)] at h
  linarith

theorem spike_cost (hn : 2 ≤ n) (hδ : 0 ≤ δ) (he : 0 < ε) :
    δ ≤ contact (spike n δ) (bottleneck n ε) 1 n 1 := by
  obtain ⟨d,_,⟨j,a,b⟩,e⟩ := contact_hit (spike n δ) (bottle_floor (by omega : 0 < n) he.le) 1
  have hj : n-1 ≤ j := by
    by_contra h
    rw [bottleneck, Int.emod_eq_of_lt (by omega) (by omega), ite_eq_right (by omega)] at b
    linarith
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (hj.trans a)
  rw [← e, drift_add, at_spike hn]
  apply le_add_of_nonneg_right
  clear * - hδ hn he
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [drift]
    exact add_nonneg ih (sub_nonneg.mpr (spike_nonneg hδ _ _))

theorem spike_delay (hn : 2 ≤ n) (hδ : 0 < δ) (he : 0 < ε)
    (h : ∀ i, gap (spike n δ) (bottleneck n ε) 1 (t+1) i =
      gap (spike n δ) (bottleneck n ε) 1 t i) :
    δ ≤ ((t : ℝ) - ((n-2 : ℕ) : ℝ)) * ε := by
  have p : 0 < n := by omega
  have a := (fixed_iff p (spike_loop hn δ) hδ.le (bottle_floor p he.le)
    (bottle_cyclic n ε) t).mp h
  have w := (terminal_iff p (spike_loop hn δ) hδ.le (bottle_floor p he.le)
    (bottle_cyclic n ε) t).mp a 1
  have b := (spike_cost hn hδ.le he).trans w.ge
  by_cases ht : n-2 ≤ t
  · have z := b.trans (work_le _ _ _ _ (Nat.zero_le _) ht)
    rw [cost, before_spike _ (by omega), Nat.cast_zero, add_zero, bottleneck,
      Int.emod_eq_of_lt (by omega) (by omega), ite_eq_right (by omega)] at z
    linarith
  · have z := b.trans (work_le_drift _ _ _ _ _)
    rw [before_spike _ (by omega)] at z
    linarith

theorem sharp_delay (hn : 2 ≤ n) (hδ : 0 < δ) (he : 0 < ε)
    (h : ((n : ℝ) * ε) ≤ δ) (t : ℕ) :
    (∀ i, gap (spike n δ) (bottleneck n ε) 1 (t+1) i =
      gap (spike n δ) (bottleneck n ε) 1 t i) ↔
    δ ≤ ((t : ℝ) - ((n-2 : ℕ) : ℝ)) * ε := by
  constructor
  · exact spike_delay hn hδ he
  · intro b
    have m := (mul_le_mul_iff_left₀ he).mp (h.trans b)
    have u : (((n + (n-2) : ℕ)) : ℝ) ≤ t := by rw [Nat.cast_add]; linarith
    have a := Nat.cast_le (α := ℝ) |>.mp u
    exact fixed_by (by omega) (spike_loop hn δ) hδ.le (bottle_floor (by omega) he.le)
      (bottle_cyclic _ _) he.le (bottle_sep n ε) (by omega) b

end Traffic
