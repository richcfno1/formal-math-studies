import Lower
import Upper
import Duplicate
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

namespace Vertical

open Filter Asymptotics

theorem multiple_lower {n h : ℕ} (hn : 37 ≤ n) (hh : 0 < h ∧ h < 10) :
    n^2*10^n ≤ 48000*10^9*R h n := by
  obtain _|n := n
  · omega
  rw [pow_succ (10:ℕ)]
  have e := lower (show 36 ≤ n by omega) hh
  have a := Nat.mul_self_le_mul_self (show n+1 ≤ 2*n by omega)
  nlinarith [Nat.mul_le_mul_right (10^n) a,transfer n hh.2]

theorem fraction {n h : ℕ} (hn : 37 ≤ n) (hh : 0 < h ∧ h < 10) :
    C h n ≤ 96000000*10^9*R h n := by
  nlinarith [upper n hh,multiple_lower hn hh]

theorem positive {n h : ℕ} (hn : 36 ≤ n) (hh : 0 < h ∧ h < 10) :
    0 < C h n := by
  have p : 0 < n := by omega
  have e := lower hn hh
  by_contra! le
  rw [show C h n = 0 by omega,mul_zero] at e
  exact (not_lt_of_ge e) (by positivity)

theorem counterexample {h : ℕ} (hh : 0 < h ∧ h < 10) :
    ¬ (fun n : ℕ => (R h n : ℝ)) =o[atTop] (fun n => (C h n : ℝ)) := by
  intro little
  obtain ⟨N,e⟩ := eventually_atTop.mp (little.def (by norm_num : (0:ℝ) < 1/192000000000000000))
  let n := N+37
  have a := e n (by unfold n; omega)
  simp only [Real.norm_natCast] at a
  have hn : 37 ≤ n := by unfold n; omega
  have b : (C h n : ℝ) ≤ 96000000*10^9*(R h n : ℝ) := by exact_mod_cast fraction hn hh
  have c : (0:ℝ) < C h n := by exact_mod_cast positive (show 36 ≤ n by omega) hh
  linarith

theorem order {h : ℕ} (hh : 0 < h ∧ h < 10) :
    (fun n : ℕ => (C h n : ℝ)) =Θ[atTop] (fun n => (n:ℝ)^2*10^n) := by
  constructor
  · apply isBigO_iff.mpr
    refine ⟨2000,Eventually.of_forall fun n => ?_⟩
    rw [Real.norm_natCast,Real.norm_of_nonneg (by positivity)]
    exact_mod_cast upper n hh
  · apply isBigO_iff.mpr
    refine ⟨1200*10^9,eventually_atTop.mpr ⟨36,fun n hn => ?_⟩⟩
    rw [Real.norm_natCast,Real.norm_of_nonneg (by positivity)]
    exact_mod_cast lower hn hh

theorem multiple_order {h : ℕ} (hh : 0 < h ∧ h < 10) :
    (fun n : ℕ => (R h n : ℝ)) =Θ[atTop] (fun n => (n:ℝ)^2*10^n) := by
  constructor
  · apply isBigO_iff.mpr
    refine ⟨2000,Eventually.of_forall fun n => ?_⟩
    rw [Real.norm_natCast,Real.norm_of_nonneg (by positivity)]
    exact_mod_cast (subcount h n).trans (upper n hh)
  · apply isBigO_iff.mpr
    refine ⟨48000*10^9,eventually_atTop.mpr ⟨37,fun n hn => ?_⟩⟩
    rw [Real.norm_natCast,Real.norm_of_nonneg (by positivity)]
    exact_mod_cast multiple_lower hn hh

theorem faster {h : ℕ} (hh : 0 < h ∧ h < 10) :
    ¬ (fun n : ℕ => (C h n : ℝ)) =O[atTop] (fun n => (n:ℝ)*10^n) := by
  intro o
  obtain ⟨c,e⟩ := isBigO_iff.mp ((order hh).2.trans o)
  obtain ⟨k,hk⟩ := exists_nat_gt c
  obtain ⟨m,hm⟩ := eventually_atTop.mp e
  let n := k+m+1
  have hn : c < (n:ℝ) := hk.trans_le (by exact_mod_cast (show k ≤ n by unfold n; omega))
  have x := hm n (by unfold n; omega)
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at x
  have pn : 0 < n := by unfold n; omega
  have y := mul_lt_mul_of_pos_right hn (by positivity : 0 < (n:ℝ)*10^n)
  nlinarith

theorem no_constant {h : ℕ} (hh : 0 < h ∧ h < 10) (κ : ℝ) :
    ¬ (fun n : ℕ => (C h n : ℝ)) ~[atTop] (fun n => κ*((n:ℝ)*10^n)) := by
  intro e
  exact faster hh (e.isBigO.trans
    ((isBigO_refl (fun n : ℕ => (n:ℝ)*10^n) atTop).const_mul_left κ))

end Vertical
