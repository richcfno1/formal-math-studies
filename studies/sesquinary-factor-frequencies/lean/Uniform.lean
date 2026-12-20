import Approximation
import Mathlib.Topology.UniformSpace.Real

noncomputable section
namespace SQ
open Finset Filter Topology

def rate (P : Test) (w : Word) (p d N : ℕ) :=
  (∑ i ∈ range N, meas P w p d i)/(N:ℝ)

def Uniform (H : ℕ → ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ N ≥ K, ∀ d : ℕ, |H d N - c| < ε

theorem Uniform.tendsto {H : ℕ → ℕ → ℝ} {c : ℝ} (h : Uniform H c) (d : ℕ) :
    Tendsto (H d) atTop (𝓝 c) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨K,hK⟩ := h ε he
  exact ⟨K,fun n hn => by rw [Real.dist_eq];exact hK n hn d⟩

variable {P : Test} {w : Word} {p : ℕ}

theorem Close.rate_bound {ε c C : ℝ} (h : Close P w p c ε C)
    {N : ℕ} (hn : 0 < (N:ℝ)) (hc : C < ε*N) (d : ℕ) :
    |rate P w p d N - c| < 2*ε := by
  have u := h d N
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at u
  rw [rate,div_sub' hn.ne',abs_div,abs_of_pos hn,div_lt_iff₀ hn]
  linarith

theorem Approx.around (h : Approx P w p) (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, ∃ K : ℕ, ∀ N ≥ K, ∀ d : ℕ,
      |rate P w p d N - c| < ε ∧ |rate (swap P) w p d N - c| < ε := by
  have hu := half_pos he
  obtain ⟨c,C,h1,h2⟩ := h _ hu
  obtain ⟨K,hK⟩ := exists_nat_gt (C/(ε/2))
  refine ⟨c,K+1,fun N hn d => ?_⟩
  have hh : (K:ℝ) < N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) hh
  have hc : C < ε/2*N := by
    rw [mul_comm]
    exact (div_lt_iff₀ hu).mp (hK.trans hh)
  simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num), mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using And.intro (h1.rate_bound hp hc d) (h2.rate_bound hp hc d)

theorem Approx.cauchy (h : Approx P w p) : CauchySeq (rate P w p 0) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨c,K,hK⟩ := h.around _ (half_pos he)
  refine ⟨K,fun i hi j hj => ?_⟩
  rw [Real.dist_eq]
  refine (abs_sub_le _ c _).trans_lt ?_
  rw [abs_sub_comm c]
  linarith [(hK i hi 0).1,(hK j hj 0).1]

theorem Approx.uniform (h : Approx P w p) :
    ∃ x : ℝ, Uniform (rate P w p) x ∧ Uniform (rate (swap P) w p) x := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete h.cauchy
  have hh (ε : ℝ) (he : 0 < ε) : ∃ K : ℕ, ∀ N ≥ K, ∀ d : ℕ,
      |rate P w p d N-x| < ε ∧ |rate (swap P) w p d N-x| < ε := by
    have hu : 0 < ε/3 := by positivity
    obtain ⟨c,K,hK⟩ := h.around _ hu
    obtain ⟨L,hL⟩ := Metric.tendsto_atTop.mp hx _ hu
    refine ⟨max K L,fun N hn d => ?_⟩
    obtain ⟨a,b⟩ := max_le_iff.mp hn
    have hc : |c-x| < ε/3+ε/3 := by
      refine (abs_sub_le _ (rate P w p 0 N) _).trans_lt ?_
      rw [abs_sub_comm c,← Real.dist_eq (rate P w p 0 N) x]
      exact add_lt_add (hK N a 0).1 (hL N b)
    obtain ⟨h1,h2⟩ := hK N a d
    constructor <;> exact (abs_sub_le _ c _).trans_lt (by linarith)
  refine ⟨x,?_,?_⟩
  · intro ε he
    obtain ⟨K,hK⟩ := hh ε he
    exact ⟨K,fun N hn d => (hK N hn d).1⟩
  · intro ε he
    obtain ⟨K,hK⟩ := hh ε he
    exact ⟨K,fun N hn d => (hK N hn d).2⟩

end SQ
