import Envelope

/-! A fixed ancillary law. A balanced common shrinkage is an equalizer and is forced. -/

noncomputable section
namespace Ancillary

open Finset

variable {I : Type} [Fintype I]

def mix (p : I → ℝ) (f : I → ℝ) : ℝ := ∑ i, p i * f i

def curve (N : I → ℕ) (p : I → ℝ) (d : I → ℕ → ℝ) (x : ℝ) : ℝ :=
  mix p (fun i => risk (N i) (d i) x)

def Balance (N : I → ℕ) (p : I → ℝ) (a R : ℝ) : Prop :=
  mix p (fun i => centre (N i) a) = R ∧ mix p (fun i => edge (N i) a) = R

theorem mix_cap (p U V : I → ℝ) (x : ℝ) :
    mix p (fun i => cap (U i) (V i) x) = cap (mix p U) (mix p V) x := by
  unfold mix cap
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem mix_diff (p : I → ℝ) (f : I → ℝ → ℝ) (h : ∀ i, Differentiable ℝ (f i))
    (x : ℝ) : HasDerivAt (fun y => mix p (fun i => f i y))
      (mix p (fun i => deriv (f i) x)) x := by
  exact HasDerivAt.fun_sum fun i _ => ((h i x).hasDerivAt.const_mul (p i))

theorem mix_op (p : I → ℝ) (f : I → ℝ → ℝ) (h : ∀ i, Differentiable ℝ (f i))
    (a x : ℝ) : mix p (fun i => op a (f i) x) =
      op a (fun y => mix p (fun i => f i y)) x := by
  rw [op, (mix_diff p f h x).deriv]
  unfold mix op
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem mix_add (p u v : I → ℝ) :
    mix p (fun i => u i + v i) = mix p u + mix p v := by
  simp only [mix,mul_add,sum_add_distrib]

theorem mix_nonneg {p u : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, 0 ≤ u i) :
    0 ≤ mix p u := sum_nonneg fun i _ => mul_nonneg (hp i) (hu i)

variable {N : I → ℕ} {p : I → ℝ} {a R : ℝ}

theorem equalizer (ha : 0 < a) (b : Balance N p a R) (x : ℝ) :
    curve N p (fun i => shrink (N i) a) x = R := by
  unfold curve
  simp only [shrink_risk _ ha]
  rw [mix_cap, b.1, b.2, cap]
  ring

theorem anchor_split (ha : 0 < a) (b : Balance N p a R) (d : I → ℕ → ℝ) (x : ℝ) :
    curve N p d x =
    cap R R x + mix p (fun i => penalty (N i) a (d i) x) +
    op a (fun y => mix p (fun i => bias (N i) a (d i) y)) x := by
  unfold curve
  simp only [risk_split _ ha]
  rw [mix_add, mix_add, mix_cap, b.1, b.2]
  exact congrArg (_ + ·) (mix_op p (fun i => bias (N i) a (d i)) (fun _ => bias_diff _ _ _) a x)

theorem anchor_comparison (hp : ∀ i, 0 < p i) (ha : 0 < a) (b : Balance N p a R)
    {d : I → ℕ → ℝ} {L : ℝ} (bound : ∀ x, -1 ≤ x → x ≤ 1 → curve N p d x ≤ L) :
    R ≤ L ∧ (R = L → ∀ i j, j ≤ N i → d i j = shrink (N i) a j) := by
  let f := fun i => bias (N i) a (d i)
  let g := fun x => mix p (fun i => penalty (N i) a (d i) x)
  have df : Differentiable ℝ (fun y => mix p (fun i => f i y)) :=
    fun x => (mix_diff p f (fun _ => bias_diff _ _ _) x).differentiableAt
  have dg (x : ℝ) (l : -1 ≤ x) (u : x ≤ 1) : 0 ≤ g x :=
    mix_nonneg (fun i => (hp i).le) (fun _ => penalty_nonneg _ _ _ l u)
  have hc (x : ℝ) (l : -1 ≤ x) (u : x ≤ 1) :
      cap R R x + g x + op a (fun y => mix p (fun i => f i y)) x ≤ cap L L x := by
    rw [show cap L L x = L by unfold cap; ring]
    exact (anchor_split ha b d x).symm.le.trans (bound x l u)
  obtain ⟨w,e⟩ := compare_caps ha df dg hc
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < a + 1 by linarith)
    linarith
  · rintro rfl i j hj
    obtain ⟨x,l,u,z⟩ := e rfl
    have y : p i * penalty (N i) a (d i) x ≤ g x :=
      single_le_sum (f := fun k => p k * penalty (N k) a (d k) x)
        (fun k _ => mul_nonneg (hp k).le (penalty_nonneg _ _ _ l.le u.le)) (mem_univ i)
    have q : penalty (N i) a (d i) x = 0 := by
      apply le_antisymm _ (penalty_nonneg _ _ _ l.le u.le)
      apply le_of_mul_le_mul_left _ (hp i)
      rwa [mul_zero, ← z]
    exact penalty_zero l u q j hj

end Ancillary
