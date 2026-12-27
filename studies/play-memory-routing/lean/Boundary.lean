import ShortTests

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Witness

open Grid

def one : Bank Unit := ⟨fun _ => 1,fun _ => zero_le_one⟩

def interval : one.Tube where
  l := fun _ => 1
  u := fun _ => 2
  ok := fun _ => by norm_num
  lo := by intro i j; simp
  hi := by intro i j; simp

theorem sharp_stability (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1) :
    interval.Program 0 [2] ∧ interval.done (one.run 0 [2+d]) ∧
    |one.run 0 [2] () - one.run 0 [2+d] ()| = travel 0 [2+d] - travel 0 [2] ∧
    travel 0 [2+d] - travel 0 [2] = d := by
  have he : one.run 0 [2+d] = fun _ => 1+d := by
    ext i
    rw [Bank.cons,Bank.nil,Bank.ascent]
    · simp [one]; ring
    · simp [one]; linarith
  have hh : one.run 0 [2] = fun _ => 1 := by
    ext i
    norm_num [Bank.cons,Bank.nil,one,Bank.step]
  have hp : interval.Program 0 [2] := by
    have hx : interval.high () = 2 := by norm_num [Bank.Tube.high,interval,one]
    rw [← hx]
    apply Bank.Tube.Program.rise (k := ()) (by simp [interval]) (by
      intro j hj; simp [one] at hj)
    apply Bank.Tube.Program.stop
    rw [hx,show one.step 0 2 = _ from hh]
    exact ⟨fun _ => le_rfl,fun _ => by simp [interval]⟩
  rw [he,hh]
  refine ⟨hp,⟨fun _ => le_add_of_nonneg_right hd,fun _ => ?_⟩,?_⟩
  · change 1+d ≤ (2:ℝ)
    linarith
  simp only [travel_cons,travel_nil,sub_zero,add_zero,abs_of_nonneg (by linarith : 0 ≤ 2+d),
    abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonpos (by linarith : 1-(1+d) ≤ 0)]
  constructor <;> ring

/-- At a hard travel budget of three, no integral excursion returning
to zero in two slots writes a nonzero value. A fractional one does. -/
theorem fractional :
    (∀ a : ℝ, whole a → travel 0 [a,0] ≤ 3 → one.run 0 [a,0] () = 0) ∧
    travel 0 [(3:ℝ)/2,0] = 3 ∧ one.run 0 [(3:ℝ)/2,0] () = 1/2 := by
  constructor
  · rintro _ ⟨k,rfl⟩ h
    simp only [travel_cons,travel_nil,sub_zero,zero_sub,abs_neg] at h
    have h₁ : (-2:ℤ) < k := by
      apply (Int.cast_lt (R := ℝ)).mp
      push_cast
      linarith [neg_le_abs (k:ℝ)]
    have h₂ : k < (2:ℤ) := by
      apply (Int.cast_lt (R := ℝ)).mp
      push_cast
      linarith [le_abs_self (k:ℝ)]
    have h₃ : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases h₃ with rfl|rfl|rfl <;> norm_num [Bank.cons,Bank.nil,Bank.step,one]
  norm_num [travel_cons,travel_nil,Bank.cons,Bank.nil,Bank.step,one]

end Witness
end Memory
