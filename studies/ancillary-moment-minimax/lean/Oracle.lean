import Attainment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! A weaker interpolation condition controls the problem with advance knowledge of the law. -/

noncomputable section
namespace Ancillary

open Finset

variable {I J : Type} [Fintype I] [Fintype J]

def Disclosed (N : I → ℕ) (M : J → ℕ) (p : I → ℝ) (A : J → I → ℝ) (R : ℝ) : Prop :=
  ∀ u, Law p A u → ∃ (d : I → ℕ → ℝ) (e : J → ℕ → ℝ),
    ∀ x, -1 ≤ x → x ≤ 1 →
      pay p A u (fun i => risk (N i) (d i) x) (fun j => risk (M j) (e j) x) ≤ R

theorem mix_joint (p : I → ℝ) (A : J → I → ℝ) (u : J → ℝ) (X : I ⊕ J → ℝ) :
    mix (Sum.elim (residual p A u) u) X = pay p A u (X ∘ Sum.inl) (X ∘ Sum.inr) := by
  simp [mix,pay,Fintype.sum_sum_type]

theorem mix_linear (p U V : I → ℝ) (z : ℝ) :
    mix p (fun i => z*U i + V i) = z*mix p U + mix p V := by
  rw [mix_add]
  unfold mix
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem mix_mono {p X Y : I → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∀ i, X i ≤ Y i) :
    mix p X ≤ mix p Y := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

variable {N : I → ℕ} {M : J → ℕ} {p : I → ℝ} {A : J → I → ℝ} {a R : ℝ}

theorem disclosed_lower (hp : ∀ i, 0 < p i) (ha : 0 < a) (b : Balance N p a R)
    {L : ℝ} (h : Disclosed N M p A L) : R ≤ L := by
  obtain ⟨d,e,g⟩ := h 0 (zero_law hp A)
  refine (anchor_comparison hp ha b (d := d) ?_).1
  intro x l r
  specialize g x l r
  rwa [pay_zero] at g

theorem disclosed_upper (hn : ∀ i, 0 < N i) (hm : ∀ j, 0 < M j)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hA : ∀ j, ∑ i, A j i = 1)
    (ha : 0 < a) (b : Balance N p a R)
    (s : ∀ j z, 0 < z → z/(M j + z) ≤ mix (A j) (fun i => z/(N i + z))) :
    Disclosed N M p A R := by
  intro u hu
  let w := Sum.elim (residual p A u) u
  let L := Sum.elim N M
  have hL : ∀ i, 0 < L i := by rintro (i|j); exact hn i; exact hm j
  have hw : ∀ i, 0 ≤ w i := by rintro (i|j); exact hu.1 i; exact hu.2 j
  have hw' : ∑ i, w i = 1 := by
    simpa [w,Fintype.sum_sum_type] using total_mass u hs hA
  obtain ⟨z,T,hz,f⟩ := calibration hL hw hw'
  have v : mix w (fun i => z/(L i + z)) = z*T + T := by
    simp only [← shrink_support _ hz]
    rw [mix_linear,f.1,f.2]
  have y : z*T + T ≤ z*R + R := by
    rw [← v,mix_joint]
    refine ((budget_iff hp A (fun i => z/(N i + z)) (fun j => z/(M j + z))).mpr
      (fun j => s j z hz) u hu).trans ?_
    have g (i : I) : z/(N i + z) ≤ z*centre (N i) a + edge (N i) a :=
      dual_bound hz (f := shrink (N i) a) (fun x _ _ => (shrink_risk _ ha x).le)
    have k := mix_mono (fun i => (hp i).le) g
    rwa [mix_linear,b.1,b.2] at k
  refine ⟨fun i => shrink (N i) z,fun j => shrink (M j) z,fun x _ _ => ?_⟩
  have g := equalizer hz f x
  rw [curve,mix_joint] at g
  have h : T ≤ R := by
    apply le_of_mul_le_mul_left _ (show 0 < z+1 by linarith)
    linarith
  exact g.le.trans h

theorem tangent {z : ℝ} (hz : 0 < z) (m n : ℕ) :
    z/(m+z) + ((m : ℝ)-n)*z/(m+z)^2 ≤ z/(n+z) := by
  have p : 0 < (m : ℝ) + z := by positivity
  have q : 0 < (n : ℝ) + z := by positivity
  field_simp
  nlinarith [sq_nonneg ((m : ℝ)-n)]

theorem positive_menu (hp : ∀ i, 0 < p i) (ha : 0 < a) (b : Balance N p a R)
    (hm : ∀ j, 0 < M j) (hA : ∀ j, ∑ i, A j i = 1) (h : ∀ j i, 0 ≤ A j i)
    (g : ∀ j, mix (A j) (fun i => (N i : ℝ)) ≤ M j) :
    Optimal N M p A R := by
  rw [optimal_iff hp ha b hm]
  intro j
  unfold P Q
  refine ⟨mix_nonneg (h j) (fun i => by unfold centre; positivity),
    mix_nonneg (h j) (fun i => by unfold edge; positivity), ?_⟩
  intro z hz
  rw [← mix_linear]
  have k (i : I) : z/(N i + z) ≤ z*centre (N i) a + edge (N i) a :=
    dual_bound hz (f := shrink (N i) a) (fun x _ _ => (shrink_risk _ ha x).le)
  refine le_trans ?_ (mix_mono (h j) k)
  refine le_trans ?_ (mix_mono (h j) (fun i => tangent hz (M j) (N i)))
  rw [mix_add]
  have y : mix (A j) (fun _ => z/(M j+z)) = z/(M j+z) := by
    rw [mix,← sum_mul,hA,one_mul]
  rw [y]
  apply le_add_of_nonneg_right
  have e : mix (A j) (fun i => ((M j : ℝ)-N i)*z/(M j+z)^2) =
      ((M j : ℝ)-mix (A j) (fun i => (N i : ℝ)))*z/(M j+z)^2 := by
    unfold mix
    simp only [div_eq_mul_inv,← mul_assoc,mul_sub,← sum_mul,sum_sub_distrib,hA,one_mul]
  rw [e]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (g j)) hz.le) (sq_nonneg _)

end Ancillary
