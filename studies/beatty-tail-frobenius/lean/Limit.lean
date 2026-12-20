import Threshold
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Beatty
open scoped Classical

variable {a r t : ℝ} {x y z : ℤ} {n p : ℕ}


open Filter Topology

def Slope (f : ℕ→ℤ) (b : ℝ) :=
  Tendsto (fun n : ℕ => (f n:ℝ)/n) atTop (𝓝 b)

def Sublinear (d : ℕ→ℤ) := Slope d 0

theorem slope_of_bound {f d : ℕ→ℤ} {C : ℤ} (h : Sublinear d)
    (hg : ∀ n, p*coin a n-C≤f n ∧ f n<p*coin a n+C+(p:ℤ)*(p-1)*d n) :
    Slope f (p*a) := by
  have hlo := (tendsto_const_nhds (x:=(p:ℝ)*a)).sub
    (tendsto_const_div_atTop_nhds_zero_nat ((p:ℝ)+C))
  have hhi := (tendsto_const_nhds (x:=(p:ℝ)*a)).add
    ((tendsto_const_div_atTop_nhds_zero_nat (C:ℝ)).add
      ((tendsto_const_nhds (x:=(p:ℝ)*(p-1))).mul h))
  simp only [sub_zero,mul_zero,add_zero] at hlo hhi
  unfold Slope
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · apply eventually_atTop.mpr
    refine ⟨1,fun n hn => ?_⟩
    have h1 : (p:ℝ)*coin a n-C≤f n := by exact_mod_cast (hg n).1
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    nlinarith [(coin_bounds a n).2]
  apply eventually_atTop.mpr
  refine ⟨1,fun n hn => ?_⟩
  have h1 : (f n:ℝ)<(p:ℝ)*coin a n+C+(p:ℝ)*(p-1)*d n := by exact_mod_cast (hg n).2
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  rw [div_le_iff₀ hp,add_mul,add_mul,div_mul_cancel₀ _ hp.ne',mul_assoc ((p:ℝ)*(p-1)),
      div_mul_cancel₀ _ hp.ne']
  nlinarith [(coin_bounds a n).1]

theorem rule_limit (ha : 1≤a) (hp : 0<p) (hu : Upper a p) (hl : Lower a p)
    {d : ℕ→ℤ} {P : ℕ→ℤ→Prop} (hr : Rule a p d P) (hd : Sublinear d) :
    Slope (lastGap P) (p*a) := by
  obtain ⟨_,_,h⟩ := rule_bounds ha hp hu hl
  exact slope_of_bound hd (fun n => (h d P hr n).2)

theorem ordinary_limit (ha : 1≤a) (hp : 0<p) (hu : Upper a p) (hl : Lower a p) :
    Slope (G a) (p*a) := by
  apply rule_limit ha hp hu hl (ordinary a p)
  simp [Sublinear,Slope]

theorem spaced_limit (ha : 1≤a) (hp : 0<p) (hu : Upper a p) (hl : Lower a p)
    {d : ℕ→ℤ} (hd : Sublinear d) (hn : ∀ n, 0≤d n) :
    Slope (lastGap (fun n => Sparse a n p (d n))) (p*a) :=
  rule_limit ha hp hu hl (fun n => ⟨hn n,fun _ => ⟨id,Sparse.can⟩⟩) hd

theorem bounded_jumps (ha : 1≤a) (hp : 0<p) (hu : Upper a p) (hl : Lower a p) :
    ∃ K : ℤ, ∀ n, 0≤G a (n+1)-G a n ∧ G a (n+1)-G a n≤K := by
  obtain ⟨C,_,h⟩ := bounds ha hp hu hl
  refine ⟨2*C+p*(⌈a⌉+1),fun n => ⟨?_,?_⟩⟩
  · apply sub_nonneg.mpr
    apply (h (n+1)).1.2
    rintro ⟨l,hh,hs⟩
    refine (h n).1.1 ⟨l,fun z hz => ?_,hs⟩
    obtain ⟨i,hi,he⟩ := hh z hz
    exact ⟨i,by omega,he⟩
  have ht : coin a (n+1)-coin a n≤⌈a⌉+1 := by
    have h1 := (coin_bounds a (n+1)).1
    push_cast at h1
    have : (coin a (n+1):ℝ)-coin a n≤(⌈a⌉:ℝ)+1 := by
      linarith [(coin_bounds a n).2,Int.le_ceil a]
    exact_mod_cast this
  linarith [(abs_le.mp (h (n+1)).2).2,(abs_le.mp (h n).2).1,
    mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg p)]

end Beatty
