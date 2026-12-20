import Blocks

noncomputable section
namespace Phi
open scoped Classical goldenRatio
open Real
local notation "τ" => (-ψ)


variable {x y z t u v : ℝ}


variable {w : List Bool}
def digits (x : ℝ) : ℕ → List Bool
  | 0 => []
  | n+1 => digit x :: digits (shift x) n

theorem starts_iff : Starts x w ↔ digits x w.length = w := by
  induction w generalizing x with
  | nil => simp [Starts,digits]
  | cons b w ih => simp [Starts,digits,ih]

theorem replay (x : ℝ) (n : ℕ) :
    x = L (digits x n)+τ^n*(shift^[n]) x := by
  induction n generalizing x with
  | zero => simp [digits,L,value]
  | succ n ih =>
    specialize ih (shift x)
    unfold L at *
    rw [digits,value,pow_succ,Function.iterate_succ_apply]
    rcases lt_or_ge x τ with h|h
    · rw [low_bit.mpr h,ite_eq_right (by decide)]
      linear_combination low_back (low_bit.mpr h) + τ*ih
    rw [high_bit.mpr h,ite_eq_left rfl]
    rw [shift_high h] at *
    linear_combination -x*tau_phi + τ*ih

theorem finite_iff (hx : 0≤x) (hu : x<1) :
    Ends x ↔ ∃ w, Legal w ∧ x=L w ∧ Starts x w := by
  constructor
  · rintro ⟨n,hn⟩
    have hs (m : ℕ) (z : ℝ) : Starts z (digits z m) := by
      induction m generalizing z with
      | zero => trivial
      | succ k ih => exact ⟨rfl,ih _⟩
    refine ⟨_,legal_of_starts hx hu (hs n x),?_,hs n x⟩
    simpa only [hn,mul_zero,add_zero] using replay x n
  rintro ⟨w,_,rfl,_⟩
  exact twin_ends (value_twin w) hx hu

theorem word_replay (h : Legal w) :
    0≤L w ∧ L w<1 ∧ Starts (L w) w := by
  exact (cylinder h).mpr ⟨0,le_rfl,by norm_num,by simp [place]⟩

theorem padded_zero (n : ℕ) : digits 0 n=List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits,low_bit.mpr tau_pos,shift_low tau_pos,mul_zero,ih,List.replicate_succ]

theorem empty_tail (h : Starts 0 w) : S w = 0 ∧ L w = 0 := by
  have he := starts_iff.mp h
  rw [padded_zero] at he
  have hp (n : ℕ) (q : ℝ) : value q (List.replicate n false)=0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,value,ih]
  rw [← he]
  exact ⟨hp _ _,hp _ _⟩

theorem width_pos (h : w≠[]) : 0<width w := by
  match w with
  | [] => contradiction
  | false::w => rw [width_low];omega
  | [true] => exact Nat.zero_lt_succ _
  | true::b::w => rw [width];all_goals simp

theorem mate_bound (h : Legal w) : |S w|≤φ^width w-1 := by
  have hp := one_lt_goldenRatio
  induction h with
  | empty => simp [S,value,width]
  | @low w _ ih =>
    have he : S (false::w)= -φ*S w := by simp [S,value]
    rw [he,width_low,pow_succ,abs_mul,abs_neg,abs_of_pos goldenRatio_pos]
    nlinarith [mul_le_mul_of_nonneg_left ih goldenRatio_pos.le]
  | @high w _ ih =>
    have he : S (true::false::w)= -φ+φ^2*S w := by
      simp only [S,value,Bool.false_eq_true,ite_false,ite_true];ring
    rw [he,width_high,pow_add]
    apply (abs_add_le _ _).trans
    rw [abs_neg,abs_of_pos goldenRatio_pos,abs_mul,abs_of_nonneg (sq_nonneg φ)]
    linarith [mul_le_mul_of_nonneg_left ih (sq_nonneg φ),goldenRatio_sq]
  | last =>
    have he : S [true] = -φ := by simp [S,value]
    rw [he,width,abs_neg,abs_of_pos goldenRatio_pos]
    linarith [goldenRatio_sq]

end Phi
