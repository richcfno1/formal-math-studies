import ValleyState
import ValleyCut

open MeasureTheory Filter
namespace Peak
open scoped Classical
noncomputable section

theorem state_lower (b : Bool) (p : List Bool) (x z : ℝ) (l : List ℝ) :
    state false (b::p) x (z::l) =
      if z < x then (if b then 0 else indicator p z 1 l) else 0 := by
  by_cases h : z < x
  · cases b <;> simp [state,edge,h,indicator,noTies,peaks_next,h.ne',not_lt.mpr h.le]
  · simp only [state,edge,Bool.false_eq_true,ite_false,List.headD_cons,h]

theorem state_higher (b : Bool) (p : List Bool) (x z : ℝ) (l : List ℝ) :
    state true (b::p) x (z::l) = if x < z then state (!b) p z l else 0 := by
  by_cases h : x < z
  · have ht : noTies z l 1 → z ≠ l.headD 1 := next_ne _ _
    rcases lt_trichotomy z (l.headD 1) with h'|h'|h'
    · cases b <;> simp [state,edge,h,h.ne,noTies,peaks_next,indicator,
        -List.headD_eq_head?_getD,h',not_lt.mpr h'.le]
    · have hn : ¬ noTies z l 1 := fun he => ht he h'
      simp [state,edge,indicator,noTies,hn]
    · cases b <;> simp [state,edge,h,h.ne,noTies,peaks_next,indicator,
        -List.headD_eq_head?_getD,h',not_lt.mpr h'.le]
  · simp only [state,edge,ite_true,List.headD_cons,h,ite_false]

theorem vol_null (n : ℕ) : vol n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vol,ih]

theorem mass_higher (b : Bool) (p : List Bool) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    mass true (b::p) x = ∫ z in x..1, mass (!b) p z := by
  rw [← cut_left _ hx, mass,List.length_cons,vol]
  apply intervalIntegral.integral_congr
  intro z _
  simp only [state_higher]
  split <;> simp [*,vol_null,mass]

theorem mass_peak (p : List Bool) (x : ℝ) : mass false (true::p) x = 0 := by
  rw [mass,List.length_cons,vol]
  simp only [state_lower,ite_true,ite_self,vol_null,intervalIntegral.integral_zero]

theorem mass_lower (p : List Bool) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    mass false (false::p) x = ∫ z in (0:ℝ)..x, mass false p z + mass true p z := by
  have h := cut_right (fun z => mass false p z + mass true p z) zero_le_one hx.1
  rw [min_eq_right hx.2] at h
  rw [← h, mass,List.length_cons,vol]
  apply intervalIntegral.integral_congr
  intro z _
  simp only [state_lower, Bool.false_eq_true,ite_false]
  split <;> simp [*,vol_null,mass_split]

end
end Peak
