import Contact
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Eventual cumulative movement and first entrance into the stationary set. -/

noncomputable section
namespace Traffic

variable {s v : ℤ → ℝ} {c δ ε : ℝ} {n t : ℕ}

theorem finite_separation (h : ∀ i, c ≤ v i) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ, j < n → v j = c ∨ ε ≤ v j - c := by
  induction n with
  | zero => exact ⟨1, by norm_num, fun _ b => by omega⟩
  | succ n ih =>
    obtain ⟨x,p,g⟩ := ih
    rcases (h n).eq_or_lt with b|b
    · refine ⟨x,p, fun j a => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|w
      · exact Or.inl b.symm
      · exact g j w
    · refine ⟨min x (v n - c), lt_min p (sub_pos.mpr b), fun j a => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|w
      · exact Or.inr (min_le_right _ _)
      · exact (g j w).imp_right ((min_le_left _ _).trans ·)

theorem positive_separation (hn : 0 < n) (hv : FloorSpeed v c n) (hc : Cyclic v n) :
    ∃ ε, 0 < ε ∧ Separated v c ε := by
  obtain ⟨x,p,q⟩ := finite_separation hv.1 n
  refine ⟨x,p,fun i => ?_⟩
  have a := Int.emod_nonneg i (show (n : ℤ) ≠ 0 by omega)
  have b := Int.emod_lt_of_pos i (show (0 : ℤ) < n by omega)
  have h := q (i%n).toNat (by omega)
  have z (k : ℤ) : v (i - k*n) = v i := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [← hc, show i - ((k : ℤ)+1)*n + n = i - k*n by ring, ih]
    | pred k ih =>
      rw [show i - (-↑k - 1)*n = i - -↑k*n + n by ring, hc, ih]
  rwa [Int.toNat_of_nonneg a, Int.emod_def, mul_comm (n : ℤ), z] at h

theorem contact_eventually (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (hc : Cyclic v n) :
    ∃ T, ∀ t ≥ T, ∀ i, work s v c t i = contact s v c n i := by
  obtain ⟨ε, p, q⟩ := positive_separation hn hv hc
  obtain ⟨k, hk⟩ := exists_nat_gt (δ / ε)
  refine ⟨2*(n-1) + k, fun t a => contact_by hn hs hδ hv p.le q (by omega) ?_⟩
  have b : (((n-2 : ℕ) + k : ℕ) : ℝ) ≤ t := Nat.cast_le.mpr (by omega)
  rw [Nat.cast_add] at b
  apply (div_le_iff₀ p).mp
  linarith

def terminal (s v : ℤ → ℝ) (c : ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  s i + contact s v c n (i+1) - contact s v c n i

theorem terminal_flow (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (hc : Cyclic v n) (i : ℤ) :
    min (v i) (terminal s v c n i) = c := by
  obtain ⟨T,h⟩ := contact_eventually hn hs hδ hv hc
  have a := movement s v c T i
  rw [h _ (by omega), h T le_rfl, gap, h T le_rfl, h T le_rfl] at a
  unfold terminal
  linarith

theorem stays (h : ∀ i, gap s v c (t+1) i = gap s v c t i) (k : ℕ) (i : ℤ) :
    gap s v c (t+k) i = gap s v c t i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, parallel, ih, ih, ← parallel, h]

theorem fixed_iff (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (hc : Cyclic v n) (t : ℕ) :
    (∀ i, gap s v c (t+1) i = gap s v c t i) ↔ ∀ i, gap s v c t i = terminal s v c n i := by
  constructor
  · intro h i
    obtain ⟨T,b⟩ := contact_eventually hn hs hδ hv hc
    rw [← stays h T i, gap, b _ (by omega), b _ (by omega), terminal]
  · intro h i
    rw [parallel, h, h, terminal_flow hn hs hδ hv hc, terminal_flow hn hs hδ hv hc,
      sub_add_cancel]

theorem terminal_iff (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (hc : Cyclic v n) (t : ℕ) :
    (∀ i, gap s v c t i = terminal s v c n i) ↔ ∀ i, work s v c t i = contact s v c n i := by
  constructor
  · intro h i
    obtain ⟨T,b⟩ := contact_eventually hn hs hδ hv hc
    have f := (fixed_iff hn hs hδ hv hc t).mpr h
    have a (k : ℕ) : work s v c (t+k) i = work s v c t i := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← Nat.add_assoc, movement, stays f, h, terminal_flow hn hs hδ hv hc,
          sub_self, add_zero, ih]
    rw [← a T, b _ (by omega)]
  · intro h i
    rw [gap, h, h, terminal]

theorem early_stationary_iff (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (hc : Cyclic v n) (t : ℕ) :
    (∀ i, gap s v c (t+1) i = gap s v c t i) ↔ ∀ i,
      (∀ d j, j ≤ d → d ≤ t → contact s v c n i ≤ cost s v c i t d j) ∧
      ∃ d j, j ≤ d ∧ d ≤ t ∧ cost s v c i t d j ≤ contact s v c n i := by
  rw [fixed_iff hn hs hδ hv hc, terminal_iff hn hs hδ hv hc]
  exact forall_congr' (fun i => work_eq_iff _ _ _ _ _ _)

theorem late_stationary_iff (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (hc : Cyclic v n) (ht : 2*(n-1) ≤ t) :
    (∀ i, gap s v c (t+1) i = gap s v c t i) ↔ ∀ i, Tests s v c n t i := by
  rw [fixed_iff hn hs hδ hv hc, terminal_iff hn hs hδ hv hc]
  exact forall_congr' (contact_iff hn hs hδ hv ht)

theorem fixed_by (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (hc : Cyclic v n) (he : 0 ≤ ε) (sep : Separated v c ε)
    (ht : 2*(n-1) ≤ t) (h : δ ≤ ((t : ℝ) - ((n-2 : ℕ) : ℝ)) * ε) :
    ∀ i, gap s v c (t+1) i = gap s v c t i := by
  rw [fixed_iff hn hs hδ hv hc, terminal_iff hn hs hδ hv hc]
  exact contact_by hn hs hδ hv he sep ht h

end Traffic
