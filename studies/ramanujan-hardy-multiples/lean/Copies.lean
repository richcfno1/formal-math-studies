import Words
namespace DigitsRH
noncomputable section
open Nat

def copies (b l : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 1 + b^l * copies b l m

variable {b l m x N : ℕ}

theorem copies_pos (b l : ℕ) (h : 0<m) : 0<copies b l m := by
  cases m with
  | zero => omega
  | succ m => rw [copies];omega

theorem copies_succ (b l m : ℕ) : copies b l (m+1)=copies b l m+b^(l*m) := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    conv_lhs => rw [copies,ih]
    conv_rhs => rw [copies,mul_add l m 1,mul_one,pow_add]
    ring

theorem copies_mul (b l m x : ℕ) :
    x*copies b l (m+1)=x+b^l*(x*copies b l m) := by rw [copies];ring

theorem copies_div (h : b^l ≡ 1 [MOD m]) : m ∣ copies b l m := by
  have a (i : ℕ) : copies b l i ≡ i [MOD m] := by
    induction i with
    | zero => exact ModEq.refl _
    | succ i ih =>
      rw [copies,Nat.add_comm i]
      simpa using (h.mul ih).add_left 1
  exact ((a m).dvd_iff (dvd_refl m)).mpr (dvd_refl m)

theorem copies_sum (hb : 1<b) (hx : x < b^l) (m : ℕ) :
    S b (x*copies b l m)=S b x*m := by
  induction m with
  | zero => simp [S,copies]
  | succ m ih => rw [copies_mul,S_split hb hx,ih];ring

theorem copies_reverse (hb : 1<b) (hx : x < b^l) (p : 0<x) (m : ℕ) :
    (digits b (x*copies b l (m+1))).length=(digits b x).length+l*m ∧
      R b (x*copies b l (m+1))=R b x*copies b l (m+1) := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    have h : 0<x*copies b l (m+1) := Nat.mul_pos p (copies_pos _ _ (by omega))
    have a := (digits_length_le_iff hb x).mpr hx
    rw [copies_mul b l (m+1),R,pad_digits hb hx h]
    constructor
    · rw [List.length_append,length_digitsAppend hb l hx,ih.1];ring
    rw [List.reverse_append,ofDigits_append,List.length_reverse,ih.1,digitsAppend,
      List.reverse_append,List.reverse_replicate,ofDigits_append,List.length_replicate,
      ofDigits_replicate_zero,zero_add]
    change R b (x*copies b l (m+1)) + _*(b^_ * R b x) = _
    rw [ih.2,←mul_assoc (b^(_+l*m)),←pow_add,
      show (digits b x).length+l*m+(l-(digits b x).length)=l*(m+1) by rw [mul_add,mul_one];omega,
      copies_succ b l (m+1)]
    ring

theorem repeatARH (hb : 1<b) (hx : 0<x) (s : S b (x+R b x) ∣ x)
    (hm : 0<m) (hl : x+R b x < b^l) (e : b^l ≡ 1 [MOD m]) :
    ARH b ((x+R b x)*copies b l m) := by
  have hp := copies_pos b l hm
  have c : S b ((x+R b x)*copies b l m) ∣ x*copies b l m := by
    rw [copies_sum hb hl]
    exact Nat.mul_dvd_mul s (copies_div e)
  obtain ⟨a,ha⟩ := c
  have p : 0<a := Nat.pos_of_mul_pos_left (ha ▸ Nat.mul_pos hx hp)
  refine ⟨by positivity,a,p,?_⟩
  rw [←ha,add_mul]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [(copies_reverse hb (by omega : x<b^l) hx j).2]

end
end DigitsRH
