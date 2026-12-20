import Factorial
import Mathlib.Data.Nat.Digits.Lemmas

namespace Lamont

variable {b n q r a d : ℕ}

def ordinaryProduct (b n : ℕ) := (Nat.digits b n).prod

theorem ordinary_drop (hb : 1 < b) (hn : b ≤ n) : ordinaryProduct b n < n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn' : 0 < n := by omega
    have hq : 0 < n/b := Nat.div_pos hn (by omega)
    have hp : ordinaryProduct b (n/b) ≤ n/b := by
      by_cases h : b ≤ n/b
      · exact (ih _ (Nat.div_lt_self hn' hb) h).le
      simp [ordinaryProduct,Nat.digits_of_lt b _ hq.ne' (by omega)]
    have hr := Nat.mod_lt n (show 0 < b by omega)
    unfold ordinaryProduct at *
    rw [Nat.digits_def' hb hn',List.prod_cons]
    exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left _ hp)
      (Nat.mul_lt_mul_of_pos_right hr hq)) (Nat.mul_div_le ..)

/-- Use the conventional expansion with digits 0 through b-1. -/
def ordinaryHeight (b n : ℕ) : ℕ :=
  if 1 < b ∧ b ≤ n then ordinaryHeight b (ordinaryProduct b n) + 1 else 0
termination_by n
decreasing_by
  rename_i h
  exact ordinary_drop h.1 h.2

def ordinary (n : ℕ) := (Finset.range (n+1)).sup (fun b => ordinaryHeight b n)

theorem ordinary_dominated (b n : ℕ) : ordinaryHeight b n ≤ ordinary n := by
  by_cases h : b ≤ n
  · exact Finset.le_sup (f:=fun b => ordinaryHeight b n) (Finset.mem_range.mpr (by omega))
  rw [ordinaryHeight,ite_eq_right (by omega)]
  exact Nat.zero_le _

theorem ordinary_two (hq : 0 < q) (hqb : q < b) (hrb : r < b) :
    ordinaryHeight b (q*b+r) = ordinaryHeight b (q*r)+1 := by
  have hb : 1 < b := by omega
  have hl : b ≤ q*b+r := by nlinarith
  have hd : (q*b+r)/b=q := Nat.div_eq_of_lt_le (by omega) (by nlinarith)
  have hm := Nat.div_add_mod (q*b+r) b
  rw [hd,Nat.mul_comm] at hm
  have he : (q*b+r)%b = r := by omega
  rw [ordinaryHeight,ite_eq_left ⟨hb,hl⟩]
  simp [ordinaryProduct,Nat.digits_def' hb (show 0 < q*b+r by omega),he,hd,
    Nat.digits_of_lt b q hq.ne' hqb,Nat.mul_comm q r]

theorem ordinary_full (hqb : q < b) (hd : 0 < d) (he : r+d=b)
    (hf : q.factorial*d < b) : ordinaryHeight b (q*b+r) = q := by
  induction q generalizing r d with
  | zero =>
    rw [ordinaryHeight,ite_eq_right (by simp; omega)]
  | succ q ih =>
    rw [ordinary_two (by omega) hqb (by omega)]
    rw [Nat.factorial_succ, Nat.mul_comm (q+1) q.factorial, Nat.mul_assoc] at hf
    have hl : (q+1)*d < b := by nlinarith [Nat.factorial_pos q]
    have hs : (q+1)*r=q*b+(b-(q+1)*d) := by
      nlinarith [Nat.sub_add_cancel hl.le,congrArg ((q+1)*·) he]
    rw [hs,ih (by omega) (by nlinarith) (by omega) hf]

def commonCutoff (q : ℕ) := (q+1)*(q+1).factorial

theorem simultaneous (q n : ℕ) (hn : commonCutoff q ≤ n) :
    ∃ b, 1 < b ∧ height b n = q ∧ ordinaryHeight b n = q := by
  let b := n/(q+1)+1
  let d := q+1-n%(q+1)
  have hb : (q+1).factorial < b := by
    unfold b
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < q+1)).mpr
      (by rw [Nat.mul_comm]; exact hn))
  rw [Nat.factorial_succ] at hb
  have hqb : q+1 < b := by nlinarith [Nat.factorial_pos q]
  have hd : 0 < d := by unfold d; have := Nat.mod_lt n (show 0 < q+1 by omega); omega
  have hf : q.factorial*d < b := by
    have : d ≤ q+1 := by unfold d; omega
    nlinarith
  have hl : d < b := by nlinarith [Nat.factorial_pos q]
  have he : n + d = (q+1)*b := by
    unfold b d
    have hm := Nat.mod_lt n (show 0 < q+1 by omega)
    nlinarith [Nat.sub_add_cancel hm.le,Nat.div_add_mod n (q+1)]
  have h : n = q*b+(b-d) := by nlinarith [Nat.sub_add_cancel hl.le]
  refine ⟨b,by omega,?_⟩
  rw [h]
  exact ⟨(factorial_test (by omega) (by omega) (by omega : b-d+d=b)).mpr hf,
    ordinary_full (by omega) hd (by omega) hf⟩

theorem ordinary_ceiling (he : ordinary n = a) : n < commonCutoff (a+1) := by
  by_contra! hc
  obtain ⟨b,_,_,h⟩ := simultaneous _ _ hc
  have := ordinary_dominated b n
  omega

theorem conjecture2 (a : ℕ) :
    BddBelow {n : ℕ | 0 < n ∧ ordinary n = a} ∧
    BddAbove {n : ℕ | 0 < n ∧ ordinary n = a} :=
  ⟨⟨1,fun _ he => he.1⟩,
    ⟨commonCutoff (a+1),fun _ he => (ordinary_ceiling he.2).le⟩⟩

end Lamont
