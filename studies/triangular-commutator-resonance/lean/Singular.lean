import Gauge

noncomputable section
namespace Pinned
open Module Submodule LinearMap
variable {F U V W X Y : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

def ExactProfile (i : U →ₗ[F] X) (P : Y →ₗ[F] V) (D : U →ₗ[F] W)
    (E : W →ₗ[F] V) (M : X →ₗ[F] Y) (K : Submodule F X) (J : Submodule F Y) : Prop :=
  K ≤ ker M ∧ K.comap i = ker D ∧ range M ≤ J ∧ J.map P = range E ∧
    finrank F X + dim J ≤ finrank F W + rk M + dim K

variable {i : U →ₗ[F] X} {P : Y →ₗ[F] V}
  {D : U →ₗ[F] W} {E : W →ₗ[F] V} {M : X →ₗ[F] Y}

theorem corner_eq {L : X →ₗ[F] W} {R : W →ₗ[F] Y} (h : PinnedPair i P D E M L R) :
    E.comp D = (P.comp M).comp i := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

theorem singular_seed (D : U →ₗ[F] W) :
    ∃ a : range D →ₗ[F] U, ∀ u, D (a u) = u := by
  obtain ⟨a,ha⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  exact ⟨a,fun u => congrArg Subtype.val (DFunLike.congr_fun ha u)⟩

variable [FiniteDimensional F W] [FiniteDimensional F X] [FiniteDimensional F Y]

omit [FiniteDimensional F Y] in
theorem exact_necessary {L : X →ₗ[F] W} {R : W →ₗ[F] Y} (h : PinnedPair i P D E M L R) :
    ExactProfile i P D E M (ker L) (range R) := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨ker_le_ker_comp _ _,(ker_comp _ _).symm,?_,(range_comp _ _).symm,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact mem_range_self R (L x)
  · have := sylvester L R
    have := nullity L
    change finrank F X + rk R ≤ _
    omega

theorem singular_sufficient (hi : Function.Injective i)
    (hc : E.comp D = (P.comp M).comp i) {K : Submodule F X} {J : Submodule F Y}
    (h : ExactProfile i P D E M K J) :
    ∃ L R, PinnedPair i P D E M L R ∧ ker L = K ∧ range R = J := by
  obtain ⟨hK,hk,hJ,hj,hb⟩ := h
  obtain ⟨a,ha⟩ := singular_seed D
  obtain ⟨b,hb'⟩ := (range E).subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr (range E).subtype_injective)
  have hb'' (v : range E) : b v = v := DFunLike.congr_fun hb' v
  let i' := i.comp a
  let P' := b.comp P
  have hi' : Function.Injective i' := by
    intro u v huv
    apply Subtype.ext
    exact (ha u).symm.trans ((congrArg D (hi huv)).trans (ha v))
  have hc' : E.rangeRestrict.comp (range D).subtype = (P'.comp M).comp i' := by
    apply LinearMap.ext
    intro u
    change E.rangeRestrict u = b (P (M (i (a u))))
    have eq : E (D (a u)) = P (M (i (a u))) := DFunLike.congr_fun hc _
    rw [← eq,(ha u)]
    exact (hb'' _).symm
  have hk' : Disjoint (range i') K := by
    apply disjoint_def.mpr
    rintro _ ⟨u,rfl⟩ hu
    have h1 : a u ∈ K.comap i := hu
    rw [hk,mem_ker,(ha u)] at h1
    rw [show u = 0 from Subtype.ext h1,map_zero]
  have hj' : J.map P' = ⊤ := by
    apply top_unique
    intro v _
    have hv : (v : V) ∈ J.map P := by rw [hj]; exact v.property
    obtain ⟨x,hx,he⟩ := hv
    exact ⟨x,hx,(congrArg b he).trans (hb'' v)⟩
  obtain ⟨L,R,⟨hl,hr,he⟩,el,er⟩ := (pinned_profile hi' (range D).subtype_injective
    E.surjective_rangeRestrict hc' K J).mpr ⟨hK,hk',hJ,hj',hb⟩
  refine ⟨L,R,⟨?_,?_,he⟩,el,er⟩
  · ext u
    have eq : L (i (a (D.rangeRestrict u))) = D u := DFunLike.congr_fun hl _
    rw [comp_apply,← eq,← sub_eq_zero,← map_sub,← mem_ker,el,← map_sub,
      ← Submodule.mem_comap,hk,mem_ker,map_sub,(ha _)]
    exact sub_self _
  · ext w
    have hm : P (R w) ∈ range E := by
      rw [← hj,← er]
      exact ⟨R w,mem_range_self R _,rfl⟩
    have eq : b (P (R w)) = E.rangeRestrict w := DFunLike.congr_fun hr w
    exact congrArg Subtype.val ((hb'' ⟨_,hm⟩).symm.trans eq)

theorem singular_profile (hi : Function.Injective i)
    (K : Submodule F X) (J : Submodule F Y) :
    (∃ L R, PinnedPair i P D E M L R ∧ ker L = K ∧ range R = J) ↔
    E.comp D = (P.comp M).comp i ∧ ExactProfile i P D E M K J := by
  constructor
  · rintro ⟨L,R,h,rfl,rfl⟩
    exact ⟨corner_eq h,exact_necessary h⟩
  exact fun ⟨hc,h⟩ => singular_sufficient hi hc h

end Pinned
