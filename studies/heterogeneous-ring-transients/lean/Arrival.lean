import Backlog
import Paths

/-! Exact time to attain the lower envelope, indexed by the *endpoint* of a rotation. -/

noncomputable section
namespace Traffic

open Classical

variable {s v : ℤ → ℝ} {c δ : ℝ} {n : ℕ}

def back (v : ℤ → ℝ) (c : ℝ) (z : ℤ) : ℕ :=
  if h : ∃ b : ℕ, v (z-b) = c then Nat.find h else 0

theorem back_min {z : ℤ} {b : ℕ} (h : v (z-b) = c) : back v c z ≤ b := by
  have a : ∃ j : ℕ, v (z-j) = c := ⟨b,h⟩
  rw [back, dite_eq_left a]
  exact Nat.find_min' a h

theorem back_spec (hv : FloorSpeed v c n) (z : ℤ) :
    back v c z < n ∧ v (z - back v c z) = c := by
  obtain ⟨j,h,e⟩ := hv.2 (z-n+1)
  have b : v (z-((n-1-j : ℕ) : ℤ)) = c := by
    rwa [show z-((n-1-j : ℕ) : ℤ) = z-n+1+j by omega]
  refine ⟨(back_min b).trans_lt (by omega), ?_⟩
  have a : ∃ l : ℕ, v (z-l) = c := ⟨_,b⟩
  rw [back, dite_eq_left a]
  exact Nat.find_spec a

def clock (s v : ℤ → ℝ) (c : ℝ) (n : ℕ) (y : ℤ) : ℕ :=
  if age s c n y = 0 then 0 else age s c n y + back v c (y - age s c n y)

theorem clock_bound (s : ℤ → ℝ) (hv : FloorSpeed v c n) (y : ℤ) :
    clock s v c n y ≤ 2*(n-1) := by
  have a := (age_spec s c n y).1
  have b := (back_spec hv (y - age s c n y)).1
  unfold clock
  split <;> omega

def wave (s : ℤ → ℝ) (c : ℝ) (n t : ℕ) (i : ℤ) : ℝ :=
  drift s c i t - peak s c n (i+t)

theorem tail_split (s : ℤ → ℝ) (c : ℝ) (i : ℤ) {d t : ℕ} (hd : d ≤ t) :
    drift s c i t = drift s c i d + block s c (i+t) (t-d) := by
  unfold block
  rw [show i + t - ((t-d : ℕ) : ℤ) = i+d by omega, ← drift_add, Nat.add_sub_of_le hd]

theorem drift_floor (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0)
    (i : ℤ) {d t : ℕ} (hd : d ≤ t) :
    wave s c n t i ≤ drift s c i d := by
  rw [wave, tail_split _ _ _ hd]
  linarith [block_le hn hs hδ (i+t) (t-d)]

theorem wave_le (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0)
    (hv : FloorSpeed v c n) (i : ℤ) (t : ℕ) :
    wave s c n t i ≤ work s v c t i := by
  obtain ⟨d,j,_,hd,e⟩ := work_attains s v c i t
  rw [e, cost]
  exact (drift_floor hn hs hδ i hd).trans (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hd)) (sub_nonneg.mpr (hv.1 _))))

theorem must_wait (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0)
    (hv : FloorSpeed v c n) (i : ℤ) (t : ℕ)
    (h : work s v c t i = wave s c n t i) : clock s v c n (i+t) ≤ t := by
  obtain ⟨d,j,hj,hd,e⟩ := work_attains s v c i t
  have a := drift_floor hn hs hδ i hd
  have b := hv.1 (i+j)
  have p := mul_nonneg (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hd)) (sub_nonneg.mpr b)
  rw [cost] at e
  have eq : wave s c n t i = drift s c i d := by linarith
  have w : ((t : ℝ) - d) * (v (i+j)-c) = 0 := by linarith
  rw [wave, tail_split _ _ _ hd] at eq
  have ha : age s c n (i+t) ≤ t-d :=
    age_min (show block s c (i+t) (t-d) = peak s c n (i+t) by linarith)
  rw [clock]
  split
  · omega
  · have pos : (d : ℝ) < t := Nat.cast_lt.mpr (by omega)
    have slow := sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left (ne_of_gt (sub_pos.mpr pos)))
    let k := age s c n (i+t)
    have bb : back v c (i+t-k) ≤ t-k-j := by
      apply back_min
      rw [show i+t-k-((t-k-j : ℕ) : ℤ) = i+j by dsimp [k]; omega]
      exact slow
    dsimp [k] at bb
    omega

theorem can_wait (s v : ℤ → ℝ) (c : ℝ) (n : ℕ) (i : ℤ) (t : ℕ)
    (h : clock s v c n (i+t) ≤ t) (hv : FloorSpeed v c n) :
    work s v c t i ≤ wave s c n t i := by
  rw [clock] at h
  split at h
  next e =>
    rw [wave, (age_zero s c n (i+t)).mp e, sub_zero]
    apply work_le_drift
  next =>
    let k := age s c n (i+t)
    let d := t-k
    let b := back v c (i+t-k)
    have a : k + b ≤ t := h
    have hd : d ≤ t := Nat.sub_le _ _
    have hj : d-b ≤ d := Nat.sub_le _ _
    refine (work_le s v c i hj hd).trans ?_
    have slow : v (i + ((d-b : ℕ) : ℤ)) = c := by
      rw [show i + ((d-b : ℕ) : ℤ) = i+t-k-b by dsimp [d]; omega]
      exact (back_spec hv _).2
    have eq : t-d = k := by dsimp [d]; omega
    rw [cost, slow, sub_self, mul_zero, wave, tail_split _ _ _ hd, eq,
      show block s c (i+t) k = peak s c n (i+t) from (age_spec _ _ _ _).2]
    linarith

theorem arrival (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0)
    (hv : FloorSpeed v c n) (i : ℤ) (t : ℕ) :
    work s v c t i = wave s c n t i ↔ clock s v c n (i+t) ≤ t :=
  ⟨must_wait hn hs hδ hv i t, fun h =>
    le_antisymm (can_wait _ _ _ _ _ _ h hv) (wave_le hn hs hδ hv _ _)⟩

end Traffic
