import Smooth
namespace Curved
noncomputable section
open Filter Asymptotics

def error (g : ℝ → ℝ) (a : ℕ → ℕ) := fun n : ℕ => (a n : ℝ) - g n

theorem littlePowers {p : ℝ} (hp : 1<p) (N : ℕ) {ε : ℝ} (hε : 0<ε) :
    error (curve p N) (path p N) =o[atTop] (fun n : ℕ => (n:ℝ)^ε) := by
  have h₀ : 0<ε/4 := by linarith
  obtain ⟨k,hk,he⟩ := chooseExponent (show 0<p by linarith) h₀
  rw [isLittleO_iff]
  intro c hc
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (start k), eventually_ge_atTop N,
    eventually_ge_atTop 2, lim.eventually (eventually_ge_atTop (1/c))] with n hn hN hn₂ hc'
  have l := bound hp.le hk he (show start k ≤ n+N by omega)
  have h : (N:ℝ) ≤ n := by exact_mod_cast hN
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn₂
  have h₃ : (0:ℝ) < n := by linarith
  rw [Nat.cast_add] at l
  have u : 1≤c*(n:ℝ)^(ε/2) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hc'
  rw [error,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (fits p N n)),
    abs_of_pos (by positivity)]
  calc
    _ ≤ ((n:ℝ)+N)^(ε/4) := l
    _ ≤ ((n:ℝ)^2)^(ε/4) := Real.rpow_le_rpow (by positivity) (by nlinarith) h₀.le
    _ = (n:ℝ)^(ε/2) := by
      rw [←Real.rpow_natCast_mul h₃.le, Nat.cast_ofNat,show 2*(ε/4)=ε/2 by ring]
    _ ≤ c*(n:ℝ)^(ε/2)*(n:ℝ)^(ε/2) := le_mul_of_one_le_left (by positivity) u
    _ = c*(n:ℝ)^ε := by rw [mul_assoc,←Real.rpow_add h₃,show ε/2+ε/2=ε by ring]

def speed (g : ℝ → ℝ) := fun n : ℕ => deriv g n

theorem speedPos {p : ℝ} (hp : 1<p) (N : ℕ) : ∀ᶠ n in atTop, 0 < speed (curve p N) n := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h₁ : 0<p := by linarith
  have h : (0:ℝ)<n := by exact_mod_cast hn
  rw [speed,(once p N h).deriv]
  positivity

theorem tiny {p : ℝ} (hp : 1<p) (N : ℕ) :
    error (curve p N) (path p N) =o[atTop] speed (curve p N) := by
  have h₀ : 0<p-1 := by linarith
  apply (littlePowers hp N h₀).trans_isBigO
  refine isBigO_iff.mpr ⟨1,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h : (0:ℝ)<n := by exact_mod_cast hn
  have h₁ : 0<p := by linarith
  rw [speed,(once p N h).deriv,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by positivity),abs_of_pos (by positivity),one_mul]
  exact le_trans (Real.rpow_le_rpow h.le (le_add_of_nonneg_right (Nat.cast_nonneg N)) h₀.le)
    (le_mul_of_one_le_left (by positivity) hp.le)

end
end Curved
