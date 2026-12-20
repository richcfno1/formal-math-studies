import Reductions
import Frame
import Plain
namespace OddGrids

theorem possible {r s k l : ℤ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hd : 0 ≤ r*s-k*l) (ht : r*s-k*l < k+s ∨ r*s-k*l=0) :
    Possible r s k l := by
  by_cases r0 : r=0
  · subst r
    exact baseBlue hs hk hl (by by_contra! z; nlinarith [mul_pos (show 0<k by omega) (show 0<l by omega)])
  by_cases s0 : s=0
  · subst s
    exact baseRed hr hk hl (by by_contra! z; nlinarith [mul_pos (show 0<k by omega) (show 0<l by omega)])
  have rp : 0 < r := by omega
  have sp : 0 < s := by omega
  by_cases carry : s ≤ r*s-k*l
  · apply frame rp sp hk hl (by omega)
    apply possible (by omega) hs hk hl
    · rw [sub_mul,one_mul]; omega
    · rw [sub_mul,one_mul]; omega
  have kp : 0 < k := by
    by_contra! h
    rw [show k=0 by omega,zero_mul] at carry
    nlinarith
  have lp : 0 < l := by
    by_contra! h
    rw [show l=0 by omega,mul_zero] at carry
    nlinarith
  by_cases rk : k ≤ r ∧ s ≤ l
  · apply peelR rk.1 sp kp rk.2
    apply possible (by omega) hs hk (by omega)
    · convert hd using 1; ring_nf
    · left; nlinarith
  by_cases sk : k ≤ s ∧ r ≤ l
  · apply peelB rp sk.1 kp sk.2 hd
    apply possible hr (by omega) hk (by omega)
    · convert hd using 1; ring_nf
    · left; nlinarith
  have le : l ≤ r := by
    by_contra! hg
    have gt : s < k := by omega
    nlinarith [mul_lt_mul_of_pos_right gt (show 0<l by omega)]
  have lt : s ≤ k := by
    by_contra! hg
    have gt : l < r := by omega
    nlinarith [mul_le_mul_of_nonneg_right hg.le hl, (show 1 ≤ r-l by omega)]
  apply peelH le sp lt lp
  apply possible (by omega) hs (by omega) hl
  · convert hd using 1; ring_nf
  · left; nlinarith
termination_by (r+s).toNat
decreasing_by all_goals omega

end OddGrids
