import Wide
import Narrow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Bins
noncomputable section
open Finset Filter Topology
variable {n m i j k : ℕ} {x y t B : ℝ}

def A (r : ℕ → ℕ) (p N : ℕ) := ∑ i ∈ range N, moment (i+1) (r (i+1)) p

def R (r : ℕ → ℕ) (N : ℕ) := A r 4 N / (A r 2 N)^2

def L (r : ℕ → ℕ) (δ : ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ range N, ∑ j ∈ range (r (i+1)+1), prob (i+1) (r (i+1)) j *
    |(j:ℝ)-mean (i+1) (r (i+1))| ^ (2+δ)) / (Real.sqrt (A r 2 N)) ^ (2+δ)

def Lyapunov (r : ℕ → ℕ) : Prop := ∃ δ : ℝ, 0<δ ∧ Tendsto (L r δ) atTop (𝓝 0)

theorem an (r : ℕ → ℕ) (p N : ℕ) : 0≤A r p N := sum_nonneg (fun _ _ => mn _ _ _)

theorem progress (r : ℕ → ℕ) (p N : ℕ) : A r p (N+1) = A r p N + moment (N+1) (r (N+1)) p :=
  sum_range_succ _ _

theorem conversion (r : ℕ → ℕ) : L r 2 = R r := by
  funext N
  unfold L R
  rw [show (2:ℝ)+2=4 by norm_num]
  simp only [Real.rpow_ofNat]
  rw [show (√(A r 2 N))^4=((√(A r 2 N))^2)^2 by ring,Real.sq_sqrt (an _ _ _)]
  rfl

theorem bound {r : ℕ → ℕ} {N : ℕ} {u c d : ℝ} (p : 0<(N:ℝ)) (q : 0<u) (b : 0<c)
    (a : 0<d) (v : (N:ℝ)*u ≤ d*A r 2 N) (g : A r 4 N ≤ c*N*u^2) :
    0<A r 2 N ∧ R r N ≤ c*d^2/N := by
  have h : 0<A r 2 N := by
    by_contra! w
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos a.le w) ((mul_pos p q).trans_le v)
  refine ⟨h,(div_le_div_iff₀ (by positivity : 0<(A r 2 N)^2) p).mpr ?_⟩
  have j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos p q).le v 2) b.le
  linarith [mul_le_mul_of_nonneg_right g p.le]

def Rate (r : ℕ → ℕ) (C : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, 0<A r 2 N ∧ R r N ≤ C/N

theorem sufficient {r : ℕ → ℕ} {C : ℝ} (h : Rate r C) : Lyapunov r := by
  refine ⟨2,by norm_num,?_⟩
  rw [conversion]
  exact squeeze_zero' (Eventually.of_forall (fun N => div_nonneg (an r 4 N) (sq_nonneg _)))
    (h.mono fun _ g => g.2) (tendsto_const_div_atTop_nhds_zero_nat C)

theorem cap (r : ℕ → ℕ) (N : ℕ) {c : ℝ} (h : ∀ i, 1 ≤ i → i ≤ N → Q i (r i) ≤ c) :
    A r 4 N ≤ (N:ℝ)*c := by
  simpa only [A,card_range,nsmul_eq_mul] using sum_le_card_nsmul (range N)
    (fun i => moment (i+1) (r (i+1)) 4) c (fun i hi =>
      h (i+1) (by omega) (by rw [mem_range] at hi;omega))

end
end Bins
