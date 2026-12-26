import Compressed
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Exact query count. The lower bound allows each next quota to depend
on the earlier observed values. -/
namespace Monge
open Finset

variable {n m : ℕ} {a : Axis n → ℝ} {b : Axis m → ℝ} {h : ℝ}
    {C D : Grid n m} {ι : Type}

/-- The probe operator also makes sense on signed curvatures. -/
noncomputable def sampleMap (a : Axis n → ℝ) (b : Axis m → ℝ) (h : ℝ) :
    (Cut n m → ℝ) →ₗ[ℝ] (Cut n m → ℝ) where
  toFun := samples a b h
  map_add' v w := by
    funext i
    simp only [samples_eq, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [samples_eq, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, mul_sum]

theorem signed_solution (ha : Admissible a b h) (z : Cut n m → ℝ) :
    ∃! w, samples a b h w = z := by
  have hi : Function.Injective (sampleMap a b h) := samples_injective ha
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hi z
  exact ⟨w,hw,fun u hu => hi (hu.trans hw.symm)⟩

noncomputable def quotaMap (a : Axis n → ℝ) (b : Axis m → ℝ) (L : ι → Grid n m) :
    (Cut n m → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun w i := penalty a b w (L i)
  map_add' v w := by
    funext i
    simp only [penalty, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [penalty, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, mul_sum]

theorem nonzero_kernel [Fintype ι] (hsize : Fintype.card ι < n * m)
    (F : (Cut n m → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    ∃ v, v ≠ 0 ∧ F v = 0 := by
  by_contra! h
  have hi : Function.Injective F := by
    intro v w he
    exact sub_eq_zero.mp (by
      by_contra hn
      exact h (v-w) hn (by rw [map_sub, he, sub_self]))
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi, Module.finrank_pi] at hle
  simp [Cut] at hle
  exact hsize.not_ge hle

/-- Perturb any interior point along a nonzero direction without leaving
the strictly positive cone. -/
theorem perturb {w v : Cut n m → ℝ} (hw : ∀ x, 0 < w x) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ x, 0 < (w + t • v) x := by
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hv
  let radius := fun x => w x / (|v x| + 1)
  obtain ⟨i,_,hi⟩ := exists_min_image univ radius ⟨u,mem_univ _⟩
  have hb (x) : 0 < |v x| + 1 := by linarith [abs_nonneg (v x)]
  have hr : 0 < radius i := div_pos (hw i) (hb i)
  refine ⟨radius i,hr,fun x => ?_⟩
  have hle := (le_div_iff₀ (hb x)).mp (hi x (mem_univ x))
  change 0 < w x + radius i * v x
  linarith only [hr, hle, mul_le_mul_of_nonneg_left (neg_le_abs (v x)) hr.le]

/-- Consistency of a completed transcript with an oracle. A deterministic
sequential policy can read the prefix of z when it chooses the next quota. -/
def Transcript (a : Axis n → ℝ) (b : Axis m → ℝ)
    (ask : (ι → ℝ) → ι → Grid n m) (C : Grid n m) (z : ι → ℝ) : Prop :=
  ∀ i, Quota a b (ask z i) ∧ IsLeast
    {u | ∃ P, Plan a b P ∧ ask z i ≤ P ∧ cost C P - cost C (north a b) = u} (z i)

theorem transcript_iff (hb : Balanced a b) (hc : IsMonge C)
    {ask : (ι → ℝ) → ι → Grid n m} {z : ι → ℝ} :
    Transcript a b ask C z ↔
      (∀ i, Quota a b (ask z i)) ∧ quotaMap a b (ask z) (bend C) = z := by
  constructor
  · intro ht
    refine ⟨fun i => (ht i).1, funext fun i => ?_⟩
    exact (penalty_exact hb (ht i).1 hc).unique (ht i).2
  · rintro ⟨hq,he⟩ i
    refine ⟨hq i, ?_⟩
    have hi : penalty a b (bend C) (ask z i) = z i := congrFun he i
    rw [← hi]
    exact penalty_exact hb (hq i) hc

theorem query_lower [Fintype ι] (hb : Balanced a b) (hc : ∀ x, 0 < bend C x)
    {ask : (ι → ℝ) → ι → Grid n m} {z : ι → ℝ} (ht : Transcript a b ask C z)
    (hsize : Fintype.card ι < n * m) :
    ∃ D, (∀ x, 0 < bend D x) ∧ ¬ SameCost C D ∧ Transcript a b ask D z := by
  let F := quotaMap a b (ask z)
  obtain ⟨v,hv,hz⟩ := nonzero_kernel hsize F
  obtain ⟨t,ht',hp⟩ := perturb hc hv
  let D := encode (bend C + t • v)
  have he : bend D = bend C + t • v := bend_encode _
  have hd : ∀ x, 0 < bend D x := by rw [he]; exact hp
  refine ⟨D,hd,?_,?_⟩
  · intro hs
    have hbend := sameCost_iff.mp hs
    rw [he] at hbend
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
    have hh : bend C x = bend C x + t * v x := congrFun hbend x
    exact mul_ne_zero ht'.ne' hx (by linarith)
  · obtain ⟨hq,hz'⟩ := (transcript_iff hb (fun x => (hc x).le)).mp ht
    apply (transcript_iff hb (fun x => (hd x).le)).mpr
    refine ⟨hq, ?_⟩
    change F (bend D) = z
    rw [he, map_add, map_smul, hz, smul_zero, add_zero]
    exact hz'

end Monge
