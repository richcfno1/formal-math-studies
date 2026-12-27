import Extremes
import Mathlib.Algebra.Polynomial.Roots

/-!
# Attainment of the extremal gaps

Relabel only the independent sets, so all relevant polynomials come from
families on one finite ground set. This avoids counting isomorphism types.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Shearer

variable {n : ℕ} {V : Type*} [Fintype V]

def familyPoly (A : Finset (Finset (Fin n))) : ℂ[X] :=
  ∑ S ∈ A, (-X)^S.card

def candidateRoots (n : ℕ) : Set ℂ :=
  ⋃ A : Finset (Finset (Fin n)), {x | x ∈ (familyPoly A).roots}

theorem candidate_finite (n : ℕ) : (candidateRoots n).Finite :=
  Set.finite_iUnion fun A => (familyPoly A).roots.finite_toSet

theorem family_representation (G : SimpleGraph V) (hn : Fintype.card V = n) :
    ∃ A : Finset (Finset (Fin n)), ∀ x : ℂ,
      (familyPoly A).eval x = I G x := by
  let e := Fintype.equivFinOfCardEq hn
  refine ⟨(univ.powerset.filter (Free G)).map e.finsetCongr.toEmbedding, fun x => ?_⟩
  rw [familyPoly, eval_finsetSum, sum_map]
  simp only [eval_pow, eval_neg, eval_X,
    Equiv.toEmbedding_apply, Equiv.finsetCongr_apply, card_map, sum_filter, I, Z, prod_const]

theorem candidate_mem {G : SimpleGraph V} {x : ℂ} (hn : Fintype.card V = n)
    (hx : I G x = 0) : x ∈ candidateRoots n := by
  obtain ⟨A, hA⟩ := family_representation G hn
  have hne : familyPoly A ≠ 0 := by
    have h0 := hA ((0 : ℝ) : ℂ)
    have h1 := ray_at_zero G (fun _ => 1) univ
    simp only [zero_mul] at h1
    intro he
    rw [he, eval_zero, real_eval, h1, Complex.ofReal_one] at h0
    exact zero_ne_one h0
  refine Set.mem_iUnion.mpr ⟨A, (mem_roots hne).mpr ?_⟩
  exact (hA x).trans hx

def PlaneGap (n : ℕ) (g : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (a : ℝ) (z : ℂ),
    Fintype.card W = n ∧ H.Connected ∧ First H a ∧ z ≠ (a : ℂ) ∧
      I H z = 0 ∧ g = ‖z - a‖

def ModulusGap (n : ℕ) (g : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (a : ℝ) (z : ℂ),
    Fintype.card W = n ∧ H.Connected ∧ First H a ∧ z ≠ (a : ℂ) ∧
      I H z = 0 ∧ g = ‖z‖ - a

theorem real_plane {g : ℝ} (hg : RealGap n g) : PlaneGap n g := by
  obtain ⟨W, inst, H, a, y, hn, hc, ha, hlt, hy, rfl⟩ := hg
  refine ⟨W, inst, H, a, y, hn, hc, ha, mt Complex.ofReal_inj.mp hlt.ne', hy, ?_⟩
  rw [← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr hlt.le)]

theorem real_modulus {g : ℝ} (hg : RealGap n g) : ModulusGap n g := by
  obtain ⟨W, inst, H, a, y, hn, hc, ha, hlt, hy, rfl⟩ := hg
  refine ⟨W, inst, H, a, y, hn, hc, ha, mt Complex.ofReal_inj.mp hlt.ne', hy, ?_⟩
  rw [Complex.norm_of_nonneg (ha.1.trans hlt).le]

theorem plane_finite (n : ℕ) : Set.Finite {g | PlaneGap n g} := by
  have hf := candidate_finite n
  refine (Set.Finite.image2 (fun z a : ℂ => ‖z - a‖) hf hf).subset ?_
  rintro g ⟨W, inst, H, a, z, hn, _, ha, _, hz, rfl⟩
  exact Set.mem_image2.mpr ⟨z, candidate_mem hn hz, a, candidate_mem hn ha.2.1, rfl⟩

theorem modulus_finite (n : ℕ) : Set.Finite {g | ModulusGap n g} := by
  have hf := candidate_finite n
  refine (Set.Finite.image2 (fun z a : ℂ => ‖z‖ - a.re) hf hf).subset ?_
  rintro g ⟨W, inst, H, a, z, hn, _, ha, _, hz, rfl⟩
  exact Set.mem_image2.mpr ⟨z, candidate_mem hn hz, a, candidate_mem hn ha.2.1, rfl⟩

theorem gap_finite (n : ℕ) : Set.Finite {g | RealGap n g} :=
  (plane_finite n).subset (fun _ hg => real_plane hg)

theorem attained_of_finite {P : ℝ → Prop} (hn : 32 ≤ n)
    (hf : Set.Finite {g | P g}) (hi : ∀ {x}, RealGap n x → P x) :
    ∃ g, P g ∧ ∀ h, P h → g ≤ h := by
  obtain ⟨a, ha, _⟩ := envelope_upper hn
  obtain ⟨g, hg, hm⟩ := hf.toFinset.exists_min_image id ⟨a, hf.mem_toFinset.mpr (hi ha)⟩
  exact ⟨g, hf.mem_toFinset.mp hg, fun h hh => hm h (hf.mem_toFinset.mpr hh)⟩

theorem gap_min {n : ℕ} (hn : 32 ≤ n) :
    ∃ g, RealGap n g ∧ ∀ h, RealGap n h → g ≤ h :=
  attained_of_finite hn (gap_finite n) (fun hg => hg)

theorem plane_min {n : ℕ} (hn : 32 ≤ n) :
    ∃ g, PlaneGap n g ∧ ∀ h, PlaneGap n h → g ≤ h :=
  attained_of_finite hn (plane_finite n) real_plane

theorem modulus_min {n : ℕ} (hn : 32 ≤ n) :
    ∃ g, ModulusGap n g ∧ ∀ h, ModulusGap n h → g ≤ h :=
  attained_of_finite hn (modulus_finite n) real_modulus

end Shearer
