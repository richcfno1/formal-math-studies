import Packets
import Mathlib.Data.Nat.Choose.Basic

namespace RayMask

def moment (d : Channel) (F : Grid) (m n : ℕ) (y : ℤ) :=
  ∑ i ∈ Finset.range (n+1),
    (Nat.choose (i+m) m : ℚ) * d.2 ^ i * F (n-i) (y-i*d.1)

theorem moment_step (d : Channel) (F : Grid) (m n : ℕ) (y : ℤ) :
    moment d F (m+1) (n+1) y = moment d F m (n+1) y + d.2 * moment d F (m+1) n (y-d.1) := by
  unfold moment
  rw [Finset.sum_range_succ',Finset.sum_range_succ' (n := n+1) (f :=
    fun i => (Nat.choose (i+m) m : ℚ) * d.2 ^ i * F (n+1-i) (y-i*d.1)),Finset.mul_sum]
  simp only [zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,Nat.cast_zero,
    zero_mul,sub_zero,Nat.sub_zero]
  rw [add_right_comm _ (F (n+1) y),← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [show i+1+(m+1) = (i+1+m)+1 by omega,Nat.choose_succ_succ,
      show i+1+m = i+(m+1) by omega,Nat.cast_add,Nat.succ_sub_succ_eq_sub,
      Nat.cast_succ,pow_succ,show y-(↑i+1)*d.1=y-d.1-↑i*d.1 by ring]
  ring

theorem moment_register (d : Channel) (F : Grid) (m : ℕ) :
    sweep (List.replicate (m+1) d) F = moment d F m := by
  induction m with
  | zero =>
    funext n y
    change scan d F n y = _
    rw [scan_weighted]
    simp [weighted,moment]
  | succ m ih =>
    rw [List.replicate_succ,sweep,← pass,ih]
    funext n y
    induction n generalizing y with
    | zero => simp [scan,moment]
    | succ n ih' => rw [scan,ih',moment_step]

theorem readings_stages (N : ℕ) (l : List Channel) (F : Grid) :
    Silent N l F ↔ ∀ i : ℕ, i < l.length → ∀ y, sweep (l.take (i+1)) F N y = 0 := by
  induction l generalizing F with
  | nil => simp [Silent]
  | cons d l ih =>
    rw [Silent,ih]
    constructor
    · rintro ⟨h₀,hs⟩ i hi y
      cases i with
      | zero => exact h₀ y
      | succ i => exact hs i (Nat.lt_of_succ_lt_succ hi) y
    · intro h
      exact ⟨h 0 (by simp),fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩

theorem moments_iff (N m : ℕ) (d : Channel) (F : Grid) :
    Silent N (List.replicate m d) F ↔ ∀ j < m, ∀ y, moment d F j N y = 0 := by
  rw [readings_stages,List.length_replicate]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [List.take_replicate,min_eq_left (show i+1 ≤ m by omega),moment_register]

end RayMask
