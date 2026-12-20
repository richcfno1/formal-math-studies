import Engine
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

namespace Slow

variable {s b n w c v a j : Nat}

theorem fill_iff : (fill n).testBit j ↔ j<n := by
  simp [fill,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

theorem scaled (hs : a<s) (h : v<b) : a+s*v < s*b := by
  have e := Nat.mul_le_mul_left s h
  rw [Nat.mul_succ] at e
  omega

theorem tile_high (l : s*(b+1)*2^n ≤ j) :
    ¬(tile (fill (s*b) <<< s) (s*(b+1)) n).testBit j := by
  induction n generalizing j with
  | zero =>
    rw [tile,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,fill_iff]
    rw [Nat.pow_zero,Nat.mul_one,Nat.mul_succ] at l
    omega
  | succ n ih =>
    rw [tile,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true]
    rw [Nat.pow_succ,← Nat.mul_assoc] at l
    rintro (h|⟨_,h⟩) <;> exact ih (by omega) h

theorem tile_iff (hv : v≤b) (ha : a<s) (hc : c < 2^n) :
    (tile (fill (s*b) <<< s) (s*(b+1)) n).testBit (a+s*v+s*(b+1)*c) ↔ 0<v := by
  have lo := scaled ha (Nat.lt_succ_of_le hv)
  induction n generalizing c with
  | zero =>
    rw [show c=0 by simp at hc; exact hc, Nat.mul_zero,Nat.add_zero,tile,
      Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,fill_iff]
    rw [Nat.mul_succ] at lo
    by_cases q : v=0
    · simp [q,Nat.not_le.mpr ha]
    have e := Nat.mul_le_mul_left s (show 1≤v by omega)
    rw [Nat.mul_one] at e
    omega
  | succ n ih =>
    rw [tile,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases h : c < 2^n
    · exact (or_iff_left (fun t => (Nat.not_le.mpr (scaled lo h)) t.1)).trans (ih h)
    · have r := Nat.mul_le_mul_left (s*(b+1)) (show 2^n≤c by omega)
      have z : s*(b+1)*2^n ≤ a+s*v+s*(b+1)*c := by omega
      rw [or_iff_right (tile_high z),and_iff_right z,
        Nat.add_sub_assoc r,← Nat.mul_sub]
      rw [Nat.pow_succ] at hc
      exact ih (by omega)

theorem mask_iff (hv : v≤b) (ha : a<s) (hc : c<n) :
    (mask s b n).testBit (a+s*v+s*(b+1)*c) ↔ 0<v := by
  rw [mask,Nat.testBit_and,Bool.and_eq_true,fill_iff]
  exact (and_iff_left (scaled (scaled ha (Nat.lt_succ_of_le hv)) hc)).trans
    (tile_iff hv ha (lt_trans hc Nat.lt_log2_self))

theorem take_iff (t : Nat) (hv : v≤b) (ha : a<s) (hc : c<n) :
    (stepPre s b n t).testBit (a+s*v+s*(b+1)*c) ↔
      0<v ∧ t.testBit (a+s*(v-1)+s*(b+1)*c) := by
  rw [stepPre,Nat.testBit_and,Bool.and_eq_true,mask_iff hv ha hc,
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  by_cases q : v=0
  · simp [q]
  have e := Nat.mul_le_mul_left s (show 1≤v by omega)
  rw [Nat.mul_one] at e
  rw [Nat.mul_sub,Nat.mul_one,show a+s*v+s*(b+1)*c-s=a+(s*v-s)+s*(b+1)*c by omega]
  exact ⟨fun u => ⟨u.2,u.1.2⟩,fun u => ⟨⟨by omega,u.2⟩,u.1⟩⟩

end Slow
