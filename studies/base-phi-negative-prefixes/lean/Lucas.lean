import Param

noncomputable section
namespace Phi
open scoped Classical goldenRatio
open Real
local notation "τ" => (-ψ)


variable {x y z t u v : ℝ}


def lucas : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n+2 => lucas (n+1)+lucas n

theorem lucas_pos (k : ℕ) : 0<lucas k := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h g => rw [lucas];omega

theorem lucas_three (k : ℕ) : 3≤lucas (k+2) := by
  induction k with
  | zero => decide
  | succ k h =>
    change 3≤lucas (k+2)+lucas (k+1)
    have := lucas_pos (k+1)
    omega

theorem lucas_trace (k : ℕ) : (lucas k:ℝ) = φ^k+ψ^k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas,goldenRatio_add_goldenConj]
  | more k h g =>
    rw [lucas,Int.cast_add,h,g,pow_succ,pow_succ,pow_add,pow_add]
    linear_combination -φ^k*goldenRatio_sq - ψ^k*goldenConj_sq

theorem signed_trace (k : ℕ) : τ^k+(-φ)^k = (-1:ℝ)^k*lucas k := by
  rw [lucas_trace,mul_add,← mul_pow,← mul_pow,neg_one_mul,neg_one_mul,add_comm]

variable {w : List Bool} {k : ℕ}

theorem pin_formula (hk : width w=k+1) (a : ℤ) :
    pin w a = base w + (-1:ℤ)^k*(a*lucas k+⌊a*φ⌋*lucas (k+1)) := by
  apply Int.cast_injective (α:=ℝ)
  unfold pin base
  rw [(place_twin w (frac_twin a)).tr_eq]
  push_cast
  rw [(value_twin w).tr_eq]
  unfold place mate atPhi atPsi
  rw [hk]
  have he : τ^(k+1)*φ=τ^k := by rw [pow_succ,mul_assoc,tau_phi,mul_one]
  have hf : (-φ)^(k+1)*ψ=(-φ)^k := by
    rw [pow_succ,mul_assoc,neg_mul,mul_comm φ,goldenConj_mul_goldenRatio,neg_neg,mul_one]
  have ht := signed_trace (k+1)
  rw [pow_succ (-1:ℝ)] at ht
  linear_combination (a:ℝ)*he + (a:ℝ)*hf + (a:ℝ)*signed_trace k - (⌊a*φ⌋:ℝ)*ht

def beat (n : ℕ) : ℤ := ⌊((n:ℤ)+1:ℤ)*φ⌋

theorem beat_neg (n : ℕ) : ⌊(-((n:ℤ)+1):ℤ)*φ⌋ = -beat n-1 := by
  have hl := frac_strict (show (n:ℤ)+1≠0 by omega)
  have hu := (frac_bounds ((n:ℤ)+1)).2
  unfold atPhi at hl hu
  unfold beat
  apply Int.floor_eq_iff.mpr
  push_cast at *
  constructor <;> linarith

theorem core_formula (hk : width w=k+1) (n : ℕ) :
    core w n = base w + ((n:ℤ)+1)*lucas k +
      (beat n + if Even (k+1) then 1 else 0)*lucas (k+1) := by
  rw [core,pin_formula hk,hk,idx]
  split
  next he =>
    have ho := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he)
    rw [ho.neg_pow,beat_neg,one_pow];ring
  next ho =>
    have he := not_not.mp (mt Nat.even_add_one.mpr ho)
    rw [he.neg_pow,one_pow];unfold beat;ring

theorem beat_zero : beat 0=1 := by
  unfold beat
  simp
  exact Int.floor_eq_iff.mpr (by
    push_cast;constructor <;> linarith [one_lt_goldenRatio,goldenRatio_lt_two])

theorem core_zero (hk : width w=k+1) :
    core w 0=base w+(if Even (k+1) then lucas (k+3) else lucas (k+2)) := by
  rw [core_formula hk,beat_zero]
  have h2 : lucas (k+2)=lucas (k+1)+lucas k := rfl
  have h3 : lucas (k+3)=lucas (k+2)+lucas (k+1) := rfl
  split <;> simp only [h3,h2] <;> ring

end Phi
