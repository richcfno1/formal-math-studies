import Blocks
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace Campbell
open scoped Classical


open Filter Topology

variable {b d m n M N r s : ℕ}

/-- Ratio to the real logarithm in the alphabet base. -/
def ratio (b n : ℕ) : ℝ :=
  (cost b n : ℝ) / (Real.log n / Real.log b)

def factor (d : ℕ) : ℝ := ((200*d:ℕ)+1 : ℕ) / (200*(d:ℝ))

theorem factor_gt (hd : 0<d) : 1 < factor d := by
  rw [factor,lt_div_iff₀ (by positivity)]
  push_cast
  linarith

theorem integer_gap (hd : 0<d) (hm : 200*d+1 ≤ m) {c : ℕ}
    (h : m+m/(100*d) < c) :
    (200*d+1)*(m+1) ≤ 200*d*c := by
  have hu : m/(100*d) < c-m := by omega
  rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.sub_mul] at hu
  have h1 : m + m*(100*d) < c*(100*d) := by omega
  nlinarith

theorem ratio_gt (hd : Safe b d) (hm : 200*d+1 ≤ Nat.log b n)
    (h : ¬ Short b d n) (hn : 1<n) : factor d < ratio b n := by
  have hb := hd.two
  have hp := hd.pos
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hr : 0 < Real.log (b:ℝ) := Real.log_pos (by exact_mod_cast (show 1<b from hb))
  have hu : Real.log (n:ℝ) / Real.log (b:ℝ) < ((Nat.log b n+1:ℕ):ℝ) := by
    rw [div_lt_iff₀ hr,← Real.log_pow]
    apply Real.log_lt_log (by positivity)
    exact_mod_cast Nat.lt_pow_succ_log_self hb n
  have he := integer_gap hp hm (lt_of_not_ge h)
  have hv : (((200*d+1:ℕ):ℝ) * ((Nat.log b n+1:ℕ):ℝ)) ≤
      (200*(d:ℝ))*(cost b n:ℝ) := by exact_mod_cast he
  rw [factor,ratio,div_lt_div_iff₀ (by positivity) (div_pos hl hr),mul_comm (cost _ _ : ℝ)]
  exact (mul_lt_mul_of_pos_left hu (by positivity)).trans_le hv

theorem large_ratio (hd : Safe b d) (hN : b^(200*d+1) ≤ n)
    (h : ¬ Short b d n) : factor d < ratio b n := by
  have hb := hd.two
  have hn : 1 < n := lt_of_lt_of_le (Nat.one_lt_pow (by omega) hb) hN
  exact ratio_gt hd (Nat.le_log_of_pow_le hb hN) h hn

theorem no_asymptotic (hd : Safe b d) :
    ¬ Tendsto (ratio b) atTop (𝓝 1) := by
  intro ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha.eventually_lt_const (factor_gt hd.pos))
  let m := N+200*d+51
  have hb := hd.two
  obtain ⟨n,hn,he,h⟩ := not_short hd (show 50≤m by unfold m;omega)
  have hu : N ≤ n := by
    have : m < b^m := Nat.lt_pow_self hb
    unfold m at *
    omega
  have hl := Nat.pow_le_pow_right (show 0<b by omega) (show 200*d+1 ≤ m by unfold m;omega)
  exact (large_ratio hd (hl.trans hn) h).not_ge (hN n hu).le

end Campbell
