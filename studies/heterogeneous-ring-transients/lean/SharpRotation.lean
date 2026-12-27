import Rotation

/-! Ring-size sharpness, both at zero drift and at strictly negative drift. -/

noncomputable section
namespace Traffic

def marker (n : ℕ) (i : ℤ) : ℝ := if i % n = 0 then 0 else 1/2

def profile (n : ℕ) (x : ℝ) (i : ℤ) : ℝ :=
  (if (i+1) % n = 0 then 1-x else 1) - marker n i + marker n (i+1)

def oneSlow (n : ℕ) (i : ℤ) : ℝ := if (i-1) % n = 0 then 1 else 2

variable {n : ℕ} {x : ℝ}

theorem wrap_mod (a n : ℤ) : (a+n)%n = a%n := by
  rw [Int.add_emod, Int.emod_self, add_zero, Int.emod_emod]

theorem slow_cyclic (n : ℕ) : Cyclic (oneSlow n) n := by
  intro i
  unfold oneSlow
  rw [show i+n-1 = i-1+n by omega, wrap_mod]

theorem slow_floor (hn : 0 < n) : FloorSpeed (oneSlow n) 1 n := by
  apply floor_periodic (slow_cyclic n) _ (z := 1) _ hn
  · intro i
    unfold oneSlow
    split <;> norm_num
  · simp [oneSlow]

theorem slow_back (hn : 0 < n) : back (oneSlow n) 1 0 = n-1 := by
  obtain ⟨a,b⟩ := back_spec (slow_floor hn) 0
  let j := back (oneSlow n) 1 0
  change j = n-1
  by_contra h
  have he : (0 : ℤ) - j - 1 + n < n := by omega
  have hh : 0 ≤ (0 : ℤ) - j - 1 + n := by omega
  have e : ((0 : ℤ) - j - 1) % n ≠ 0 := by
    rw [← wrap_mod, Int.emod_eq_of_lt hh he]
    omega
  change oneSlow n (0-j) = 1 at b
  rw [oneSlow, ite_eq_right e] at b
  linarith

theorem profile_cyclic (n : ℕ) (x : ℝ) : Cyclic (profile n x) n := by
  intro i
  unfold profile marker
  rw [show i+n+1 = i+1+n by omega]
  simp only [wrap_mod]

theorem profile_valid (n : ℕ) (hx : x ≤ 1/2) (i : ℤ) : 0 ≤ profile n x i := by
  unfold profile marker
  split_ifs <;> linarith

theorem profile_drift (x : ℝ) {k : ℕ} (hk : k < n) :
    drift (profile n x) 1 0 k = marker n k := by
  induction k with
  | zero => simp [drift, marker]
  | succ k ih =>
    have e : ((k : ℤ)+1) % n ≠ 0 := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [drift, ih (by omega), zero_add, profile, ite_eq_right e, Nat.cast_succ]
    ring

theorem profile_loop (hn : 0 < n) (x : ℝ) : Loop (profile n x) 1 n (-x) := by
  refine (loop_iff _ _ _ _).mpr ⟨profile_cyclic _ _, ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [drift, profile_drift _ (by omega), zero_add, profile,
    show (k : ℤ) + 1 = ((k+1 : ℕ) : ℤ) by omega]
  have a : marker (k+1) ((k+1 : ℕ) : ℤ) = 0 := by simp [marker]
  rw [a, Int.emod_self, ite_eq_left rfl]
  ring

theorem profile_transfer (n : ℕ) (hx : 0 ≤ x) :
    Transfer (profile n x) (fun i => if (i+1) % n = 0 then 1-x else 1) 1 (marker n) := by
  intro i
  unfold profile marker
  dsimp only
  split_ifs <;> refine ⟨by linarith, by linarith, rfl, ?_⟩ <;> intro a <;> linarith

theorem marker_anchor (hn : 0 < n) : Anchored (marker n) n := by
  intro y
  have a := Int.emod_nonneg y (show (n : ℤ) ≠ 0 by omega)
  have b := Int.emod_lt_of_pos y (show (0 : ℤ) < n by omega)
  refine ⟨(y % n).toNat, by omega, ?_⟩
  rw [marker, Int.toNat_of_nonneg a, Int.sub_emod, Int.emod_emod, sub_self,
    Int.zero_emod, ite_eq_left rfl]

theorem profile_age (hn : 0 < n) (hx : 0 ≤ x) :
    age (profile n x) 1 n (n-1 : ℤ) = n-1 := by
  have e := reflection_unique (transfer_reflect (profile_transfer n hx)) (marker_anchor hn)
  have b := peak_reset hn (profile_loop hn x) (neg_nonpos.mpr hx) (n-1)
  rw [← e] at b
  have h := (age_spec (profile n x) 1 n (n-1 : ℤ)).1
  rw [marker, Int.emod_eq_of_lt (by omega) (by omega)] at b
  split at b
  · omega
  · linarith

theorem sharp_rotation (hn : 0 < n) (hx : 0 ≤ x) (u : x ≤ 1/2) (t : ℕ) :
    (∀ i, 0 ≤ profile n x i) ∧ Loop (profile n x) 1 n (-x) ∧
    Cyclic (oneSlow n) n ∧ FloorSpeed (oneSlow n) 1 n ∧
    ((∀ i, gap (profile n x) (oneSlow n) 1 t i ≤ 1) ↔ 2*(n-1) ≤ t) := by
  refine ⟨profile_valid n u, profile_loop hn x, slow_cyclic n, slow_floor hn, ?_⟩
  rw [rotation_iff hn (profile_loop hn x) (neg_nonpos.mpr hx) (slow_floor hn)]
  constructor
  · intro h
    specialize h (n-1)
    rw [clock, profile_age hn hx, show (n : ℤ)-1-((n-1 : ℕ) : ℤ) = 0 by omega,
      slow_back hn] at h
    split at h <;> omega
  · exact fun h y => (clock_bound _ (slow_floor hn) y).trans h

end Traffic
