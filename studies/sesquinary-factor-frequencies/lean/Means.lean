import Uniform
import Mathlib.Topology.Algebra.Ring.Real

noncomputable section
namespace SQ
open Finset Filter Topology

def μ (w : Word) (P : Test) : ℝ := limUnder atTop (rate P w 1 0)

variable {P : Test} {w : Word} {s l p : ℕ}

theorem System.uniform_one (hw : System w s) (h : Local P l) :
    Uniform (rate P w 1) (μ w P) ∧ μ w (swap P) = μ w P := by
  obtain ⟨x,hx,hy⟩ := (hw.approx h (show Nat.Coprime 3 1 by decide)).uniform
  unfold μ
  rw [(hx.tendsto 0).limUnder_eq,(hy.tendsto 0).limUnder_eq]
  exact ⟨hx,rfl⟩

theorem System.limit (hw : System w s) (h : Local P l) :
    Tendsto (rate P w 1 0) atTop (𝓝 (μ w P)) := (hw.uniform_one h).1.tendsto _

theorem residue_rates (P : Test) (w : Word) (p N : ℕ) :
    p * rate P w 1 0 (p*N) = ∑ j ∈ range p, rate P w p j N := by
  unfold rate
  rw [tile]
  simp only [div_eq_mul_inv,← sum_mul]
  simp only [← div_eq_mul_inv]
  simp only [meas,one_mul,add_zero,Nat.cast_mul]
  by_cases hp : p=0
  · simp [hp]
  · rw [← mul_div_assoc,mul_div_mul_left _ _ (by positivity : (p:ℝ) ≠ 0)]

theorem System.scaled_limit (hw : System w s) (h : Local P l) (hp : 0 < p) :
    Tendsto (fun N => ∑ j ∈ range p, rate P w p j N) atTop (𝓝 (p * μ w P)) := by
  have hs : Tendsto (fun N : ℕ => p*N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hp) tendsto_id
  simpa only [Function.comp_def,residue_rates] using
    (((hw.limit h).comp hs).const_mul (p:ℝ))

theorem System.uniform (hw : System w s) (h : Local P l) (hp : Nat.Coprime 3 p) :
    Uniform (rate P w p) (μ w P) := by
  obtain ⟨x,hx,_⟩ := (hw.approx h hp).uniform
  have hsum := tendsto_finsetSum (f:=fun j => rate P w p j) (a:=fun _ => x)
    (range p) (fun j _ => hx.tendsto j)
  simp only [sum_const,card_range,nsmul_eq_mul] at hsum
  have hu : 0 < p := Nat.pos_of_ne_zero fun e => not_multiple hp (by simp [e])
  have he : μ w P = x := mul_left_cancel₀ (by positivity : (p:ℝ) ≠ 0)
    (tendsto_nhds_unique (hw.scaled_limit h hu) hsum)
  exact he.symm ▸ hx

theorem System.sum_means {Q : Test} {m : ℕ} (hw : System w s)
    (h : Local P l) (g : Local Q m) {c : ℝ} (e : ∀ u, P u + Q u = c) :
    μ w P + μ w Q = c := by
  have hs := (hw.limit h).add (hw.limit g)
  refine tendsto_nhds_unique hs (tendsto_const_nhds.congr' ?_)
  apply eventually_atTop.mpr
  refine ⟨1,fun n hn => ?_⟩
  change c = rate P w 1 0 n + rate Q w 1 0 n
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [rate,rate,← add_div,← sum_add_distrib]
  simp only [meas,e,sum_const,card_range,nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hn']

end SQ
