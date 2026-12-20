import Horner

namespace Sun
noncomputable section
open Finset Poly
theorem R_pos {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 1 ≤ n) : 0 < R x n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  rw [R, sum_range_succ',sum_range_succ']
  have p : 0 ≤ ∑ k ∈ range m, ((m+1).choose (k+1+1) : ℝ) *
      (((m+1)+(k+1+1)).choose (k+1+1) : ℝ) / (2*(k+1+1:ℕ)-1:ℝ) * x^(k+1+1) := by
    apply sum_nonneg
    intro i _
    apply mul_nonneg
    · apply div_nonneg (by positivity)
      push_cast
      linarith [(Nat.cast_nonneg (α:=ℝ) i)]
    · exact pow_nonneg (by linarith) _
  push_cast at h p
  have e : 1 < ((m:ℝ)+1)*(m+1+1)*x := by
    nlinarith [mul_nonneg (show 0 ≤ ((m:ℝ)+1)*(m+1+1) by positivity) (sub_nonneg.mpr hx)]
  norm_num only [Nat.add_zero, Nat.zero_add,Nat.choose_zero_right,Nat.choose_one_right,
    Nat.cast_zero,Nat.cast_one, Nat.cast_add, pow_zero,pow_one,mul_one,one_mul,mul_zero,
    zero_sub,div_neg,div_one] at *
  linarith only [p,e]

namespace Poly
def row : ℕ → P
| 1 => [1,2]
| 2 => [7,10,2]
| 3 => [25,44,22,4]
| 4 => [87,204,174,68,10]
| 5 => [329,1006,1226,752,230,28]
| 6 => [1359,5174,8188,6896,3250,812,84]
| 7 => [6001,27320,53076,57000,36510,13944,2940,264]
| 8 => [27759,146744,337588,441256,358310,185080,59388,10824,858]
| 9 => [132689,797626,2119196,3265712,3216490,2099804,908628,251328,40326,2860]
| 10 => [649815,4373634,13175214,23391408,27104910,21419916,11691792,4352832,1057914,151580,9724]
| 11 => [3242377,24144548,81305722,163433164,217891490,202313440,133501872,62611296,20453862,4433000,573716,33592]
| 12 => [16421831,134008900,498803666,1119819020,1688826940,1802556896,1396259760,790892256,325151970,94625960,18504772,2183480,117572]
| 13 => [84196761,747065190,3045525174,7553088288,12714617700,15341743368,13651727376,9070987200,4500857790,1647162660,432183180,76992864,8347612,416024]
| 14 => [436129183,4179988718,18521412568,50289761056,93481599980,125848832872,126539334600,96540459840,56160703170,24791209300,8174947352,1952770144,319443124,32033848,1485800]
| _ => []

def step (n : ℕ) : Bool :=
  add (scale (n+3) (row (n+3))) (mul [7*n+15,4*n+10] (row (n+1))) ==
  add (mul [7*n+13,4*n+6] (row (n+2))) (scale (n+1) (row n))

theorem step_ok (n : ℕ) (hn : 1 ≤ n) (hm : n ≤ 11) : step n = true := by
  have a : (List.range 11).all (fun j => step (j+1)) = true := by decide +kernel
  simpa [show n-1+1=n by omega] using
    (List.all_eq_true.mp a (n-1) (List.mem_range.mpr (by omega)))

theorem row_ok (t : ℝ) (n : ℕ) (hn : 1 ≤ n) (hm : n ≤ 14) :
    R (1+t) n = val t (row n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hb : n ≤ 3
    · rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl <;>
        norm_num [R,sum_range_succ,Nat.choose,row,val] <;> ring
    obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3, by omega⟩
    have a := step_ok k (by omega) (by omega)
    rw [step,beq_iff_eq] at a
    have b := congrArg (val t) a
    simp only [val_add,val_scale,val_mul,val, Nat.cast_add,Nat.cast_mul, Nat.cast_ofNat] at b
    have q := recurrence (1+t) k
    rw [ih (k+2) (by omega) (by omega) (by omega), ih (k+1) (by omega) (by omega) (by omega),
        ih k (by omega) (by omega) (by omega)] at q
    apply mul_left_cancel₀ (show (k:ℝ)+3 ≠ 0 by positivity)
    push_cast at b
    linear_combination q - b

end Poly
end
end Sun
