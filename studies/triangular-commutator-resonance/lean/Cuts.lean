import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

noncomputable section
namespace Pinned
open Module Submodule LinearMap
variable {F U V W X Y : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

def dim (S : Submodule F X) : ℕ := finrank F S
def rk (L : X →ₗ[F] Y) : ℕ := dim (range L)

theorem zero_on {S : Submodule F X} {x : X} (h : x ∉ S) :
    ∃ f : X →ₗ[F] F, f x ≠ 0 ∧ ∀ v ∈ S, f v = 0 := by
  obtain ⟨f,hf,he⟩ := exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨f,hf,fun v hv => ?_⟩
  have hm : f v ∈ S.map f := ⟨v,hv,rfl⟩
  rwa [he,mem_bot] at hm

theorem split_section (P : X →ₗ[F] U) (S : Submodule F X) (h : S.map P = ⊤) :
    ∃ g : U →ₗ[F] X, (∀ u, P (g u) = u) ∧ (∀ u, g u ∈ S) := by
  obtain ⟨g,hg⟩ := (P.comp S.subtype).exists_rightInverse_of_surjective
    (by rw [range_comp,range_subtype,h])
  exact ⟨S.subtype.comp g, fun u => DFunLike.congr_fun hg u, fun u => (g u).property⟩

theorem pseudo_inverse (L : X →ₗ[F] W) :
    ∃ s : W →ₗ[F] X, ∀ x, L (s (L x)) = L x := by
  obtain ⟨g,hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective
    L.range_rangeRestrict
  obtain ⟨s,hs⟩ := g.exists_extend
  refine ⟨s,fun x => ?_⟩
  have eq : s (L x) = g (L.rangeRestrict x) := DFunLike.congr_fun hs (L.rangeRestrict x)
  rw [eq]
  exact congrArg Subtype.val (DFunLike.congr_fun hg (L.rangeRestrict x))

theorem project_away (i : U →ₗ[F] X) (K : Submodule F X) (hi : Function.Injective i)
    (hk : Disjoint (range i) K) :
    ∃ a : X →ₗ[F] U, (∀ x, a (i x) = x) ∧ (∀ x ∈ K, a x = 0) := by
  have h : ker (K.mkQ.comp i) = ⊥ := by
    rw [ker_comp,ker_mkQ]
    apply eq_bot_iff.mpr
    intro x hx
    have eh : i x = 0 := disjoint_def.mp hk _ (mem_range_self i x) hx
    exact (mem_bot F).mpr (hi (eh.trans (map_zero i).symm))
  obtain ⟨b,hb⟩ := (K.mkQ.comp i).exists_leftInverse_of_injective h
  refine ⟨b.comp K.mkQ,fun x => DFunLike.congr_fun hb x,fun x hx => ?_⟩
  rw [comp_apply,show K.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx,map_zero]

variable [FiniteDimensional F U] [FiniteDimensional F V] [FiniteDimensional F W]
  [FiniteDimensional F X] [FiniteDimensional F Y]

omit [FiniteDimensional F W] in
theorem nullity (L : X →ₗ[F] W) : rk L + dim (ker L) = finrank F X :=
  L.finrank_range_add_finrank_ker

omit [FiniteDimensional F W] in
theorem rank_image (L : X →ₗ[F] W) (S : Submodule F X) :
    dim (S.map L) + dim (S ⊓ ker L) = dim S := by
  have h := (L.comp S.subtype).finrank_range_add_finrank_ker
  rw [range_comp,range_subtype,← finrank_map_subtype_eq S (ker _),
    ker_comp,map_comap_eq,range_subtype] at h
  exact h

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem rank_product (L : X →ₗ[F] W) (R : W →ₗ[F] Y) :
    rk (R.comp L) + dim (range L ⊓ ker R) = rk L := by
  unfold rk
  rw [range_comp]
  exact rank_image R (range L)

theorem dim_le {A B : Submodule F X} (h : A ≤ B) : dim A ≤ dim B := finrank_mono h

theorem dim_lt {A B : Submodule F X} (h : A < B) : dim A < dim B :=
  finrank_lt_finrank_of_lt h

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem sylvester (L : X →ₗ[F] W) (R : W →ₗ[F] Y) :
    rk L + rk R ≤ finrank F W + rk (R.comp L) := by
  have := rank_product L R
  have := nullity R
  have := dim_le (inf_le_right : range L ⊓ ker R ≤ ker R)
  omega

theorem disjoint_max (A B : Submodule F X) :
    ∃ K ≤ A, Disjoint B K ∧ dim K + dim (A ⊓ B) = dim A := by
  obtain ⟨D,hd⟩ := (A ⊓ B).exists_isCompl
  have hs : A ⊓ B ⊔ A ⊓ D = A := by
    rw [inf_comm A D,← sup_inf_assoc_of_le _ inf_le_left,hd.sup_eq_top,top_inf_eq]
  have h : Disjoint B (A ⊓ D) := by
    exact disjoint_def.mpr (fun x hx hx' => disjoint_def.mp hd.disjoint _ ⟨hx'.1,hx⟩ hx'.2)
  have hr := finrank_sup_add_finrank_inf_eq (A ⊓ B) (A ⊓ D)
  rw [hs,(h.mono_left (inf_le_right : A ⊓ B ≤ B)).eq_bot,finrank_bot] at hr
  exact ⟨A ⊓ D,inf_le_left,h,by unfold dim; omega⟩

end Pinned
