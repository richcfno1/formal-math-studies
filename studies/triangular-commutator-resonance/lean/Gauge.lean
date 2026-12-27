import Spectrum

noncomputable section
namespace Pinned
open Module Submodule LinearMap
variable {F U V W X Y : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

def Compatible (i : U →ₗ[F] X) (P : Y →ₗ[F] V) (M : X →ₗ[F] Y) (c : ℕ) : Prop :=
  finrank F U + finrank F V + rk M ≤ c + rk (M.comp i) + rk (P.comp M)

variable {i : U →ₗ[F] X} {P : Y →ₗ[F] V}
  {D : U →ₗ[F] W} {E : W →ₗ[F] V} {M : X →ₗ[F] Y}

variable [FiniteDimensional F W] [FiniteDimensional F X] [FiniteDimensional F Y]

theorem pinned_exists (hi : Function.Injective i) (hp : Function.Surjective P)
    (hd : Function.Injective D) (he : Function.Surjective E)
    (hc : E.comp D = (P.comp M).comp i) :
    (∃ L R, PinnedPair i P D E M L R) ↔ Compatible i P M (finrank F W) := by
  unfold Compatible
  constructor
  · rintro ⟨L,R,h⟩
    have hg := (rank_spectrum hi hp hd he hc _ _).mp ⟨L,R,h,rfl,rfl⟩
    unfold Region at hg
    omega
  · intro h
    obtain ⟨K,hK,hk,eh⟩ := disjoint_max (ker M) (range i)
    obtain ⟨J,hJ,hj,ej⟩ := least_image hp M
    have ht := rank_product i M
    rw [injective_rank hi,inf_comm] at ht
    have := nullity M
    obtain ⟨L,R,hl,_,_⟩ := (pinned_profile hi hd he hc K J).mpr ⟨hK,hk,hJ,hj,by omega⟩
    exact ⟨L,R,hl⟩

/-- Change of intermediate basis fixing both prescribed pieces. -/
def Gauge (D : U →ₗ[F] W) (E : W →ₗ[F] V)
    (L L' : X →ₗ[F] W) (R R' : W →ₗ[F] Y) : Prop :=
  ∃ g : W ≃ₗ[F] W, (∀ u, g (D u) = D u) ∧ (∀ w, E (g w) = E w) ∧
    (∀ x, g (L x) = L' x) ∧ (∀ w, R' (g w) = R w)

variable {L L' : X →ₗ[F] W} {R R' : W →ₗ[F] Y}

omit [FiniteDimensional F W] [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem gauge_equal (hg : Gauge D E L L' R R') : ker L = ker L' ∧ range R = range R' := by
  obtain ⟨g,_,_,ha,hb⟩ := hg
  constructor
  · ext x
    rw [mem_ker,mem_ker,← ha,g.map_eq_zero_iff]
  · apply le_antisymm
    · rintro _ ⟨w,rfl⟩
      exact ⟨g w,hb w⟩
    · rintro _ ⟨w,rfl⟩
      exact ⟨g.symm w,by rw [← hb (g.symm w),g.apply_symm_apply]⟩

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem factor_equivalence (h : R.comp L = R'.comp L')
    (hk : ker L = ker L') (hr : range R = range R') :
    ∃ g : W ≃ₗ[F] W, (∀ x, g (L x) = L' x) ∧ (∀ w, R' (g w) = R w) := by
  let A := range L
  let B := range R
  let r := R.rangeRestrict
  let r' := R'.codRestrict B (fun w => by rw [show B = range R' from hr]; exact mem_range_self _ _)
  obtain ⟨s,hs⟩ := pseudo_inverse L
  let d := L'.comp (s.comp A.subtype)
  have hs' (x : A) : L (s x) = (x : W) := by
    obtain ⟨y,hy⟩ := x.property
    rw [← hy,hs]
  have he (x) : d (L.rangeRestrict x) = L' x := by
    change L' (s (L x)) = L' x
    rw [← sub_eq_zero,← map_sub,← mem_ker,← hk,mem_ker,map_sub,hs,sub_self]
  have hd : Function.Injective d := by
    rw [← ker_eq_bot]
    refine eq_bot_iff.mpr ?_
    intro x hx
    have hi : s x ∈ ker L' := hx
    rw [← hk,mem_ker,hs'] at hi
    exact (mem_bot F).mpr (Subtype.ext hi)
  have hr' : Function.Surjective r' := by
    intro y
    obtain ⟨x,hx⟩ := (show (y : Y) ∈ range R' by rw [← hr]; exact y.property)
    exact ⟨x,Subtype.ext hx⟩
  have hc : r'.comp d = r.comp A.subtype := by
    ext x
    change R' (L' (s x)) = R x
    exact (DFunLike.congr_fun h (s x)).symm.trans (congrArg R (hs' x))
  have hm : dim (ker r) ≤ dim (⊥ : Submodule F W) + dim (ker r') := by
    have h1 := nullity r
    have h2 := nullity r'
    rw [surjective_rank (show Function.Surjective r from R.surjective_rangeRestrict)] at h1
    rw [surjective_rank hr'] at h2
    unfold B at h2
    omega
  obtain ⟨g,ha,hb,hg⟩ := exact_left A.subtype_injective hd hr' hc bot_le disjoint_bot_right hm
  have hgi := ker_eq_bot.mp hg
  let u := LinearEquiv.ofBijective g ⟨hgi,LinearMap.injective_iff_surjective.mp hgi⟩
  exact ⟨u,fun x => (DFunLike.congr_fun ha (L.rangeRestrict x)).trans (he x),
    fun w => congrArg Subtype.val (DFunLike.congr_fun hb w)⟩

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem gauge_iff (h : PinnedPair i P D E M L R) (h' : PinnedPair i P D E M L' R') :
    Gauge D E L L' R R' ↔ ker L = ker L' ∧ range R = range R' := by
  refine ⟨gauge_equal,?_⟩
  rintro ⟨hk,hr⟩
  obtain ⟨g,ha,hb⟩ := factor_equivalence (h.2.2.trans h'.2.2.symm) hk hr
  refine ⟨g,?_,?_,ha,hb⟩
  · intro u
    rw [← h.1,comp_apply,ha]
    exact DFunLike.congr_fun (h'.1.trans h.1.symm) u
  · intro w
    rw [← h'.2.1,comp_apply,hb]
    exact DFunLike.congr_fun (h.2.1.trans h'.2.1.symm) w

end Pinned
