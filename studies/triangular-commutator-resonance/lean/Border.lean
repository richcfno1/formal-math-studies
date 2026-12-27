import Blocks

noncomputable section
namespace Pinned
open Module Submodule LinearMap
variable {F U V W X Y : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

def Completed (A B : U →ₗ[F] U) (M : U × X →ₗ[F] U × Y) : Prop :=
  ∃ s t c d e f, bracket (block A s c e) (block B t d f) = output M

def Fiber (A B : U →ₗ[F] U) (M : U × X →ₗ[F] U × Y)
    (L : U × X →ₗ[F] U × U) (R : U × U →ₗ[F] U × Y) : Prop :=
  ∃ s t c d e f, bracket (block A s c e) (block B t d f) = output M ∧
    firstFactor A B c d = L ∧ lastFactor A B s t = R

variable {A B : U →ₗ[F] U} {M : U × X →ₗ[F] U × Y}
  {L : U × X →ₗ[F] U × U} {R : U × U →ₗ[F] U × Y}

theorem fiber_pinned :
    Fiber A B M L R ↔ PinnedPair (inl F U X) (LinearMap.fst F U Y) (stack A B) (row A B) M L R := by
  constructor
  · rintro ⟨s,t,c,d,e,f,h,rfl,rfl⟩
    rw [block_product] at h
    exact ⟨first_pin ..,last_pin ..,output_inj h⟩
  · rintro ⟨hl,hr,he⟩
    obtain ⟨c,d,rfl⟩ := first_free hl
    obtain ⟨s,t,rfl⟩ := last_free hr
    exact ⟨s,t,c,d,0,0,by rw [block_product,he],rfl,rfl⟩

theorem completed_fiber : Completed A B M ↔ ∃ L R, Fiber A B M L R := by
  constructor
  · rintro ⟨s,t,c,d,e,f,h⟩
    exact ⟨_,_,s,t,c,d,e,f,h,rfl,rfl⟩
  · rintro ⟨_,_,s,t,c,d,e,f,h,_,_⟩
    exact ⟨s,t,c,d,e,f,h⟩

def inner (M : U × X →ₗ[F] U × Y) :=
  ((LinearMap.fst F U Y).comp M).comp (inl F U X)

def leftRank (M : U × X →ₗ[F] U × Y) := rk (M.comp (inl F U X))
def topRank (M : U × X →ₗ[F] U × Y) := rk ((LinearMap.fst F U Y).comp M)

def Boundary (A B : U →ₗ[F] U) (M : U × X →ₗ[F] U × Y) : Prop :=
  bracket A B = inner M ∧ ker (stack A B) ≤ ker (M.comp (inl F U X)) ∧
  range ((LinearMap.fst F U Y).comp M) ≤ range (row A B)

def slack (A B : U →ₗ[F] U) :=
  2 * finrank F U - (rk (stack A B) + rk (row A B))

theorem boundary_agrees : Boundary A B M ↔
    Agrees (inl F U X) (LinearMap.fst F U Y) (stack A B) (row A B) M := by
  rw [Agrees,corner_product]
  rfl

variable [FiniteDimensional F U] [FiniteDimensional F X] [FiniteDimensional F Y]

theorem slack_exact (A B : U →ₗ[F] U) :
    slack A B + rk (stack A B) + rk (row A B) = 2 * finrank F U := by
  have := nullity (stack A B)
  have : rk (row A B) ≤ finrank F U := dim_bound _
  unfold slack
  omega

theorem commutator_image : Completed A B M ↔
    Boundary A B M ∧ rk M ≤ leftRank M + topRank M + slack A B := by
  simp only [completed_fiber,fiber_pinned,product_test (M := M) (D := stack A B) (E := row A B) (P := LinearMap.fst F U Y) (i := inl F U X) inl_injective fst_surjective,
    boundary_agrees]
  apply and_congr_right
  intro _
  rw [Capacity,finrank_prod,leftRank,topRank]
  have := slack_exact A B
  omega

theorem commutator_spectrum (a b : ℕ) :
    (∃ L R, Fiber A B M L R ∧ rk L = a ∧ rk R = b) ↔
    Boundary A B M ∧
      Spectrum (inl F U X) (LinearMap.fst F U Y) (stack A B) (row A B) M a b := by
  simp only [fiber_pinned,boundary_agrees]
  exact full_spectrum inl_injective fst_surjective a b

theorem commutator_orbits (K : Submodule F (U × X)) (J : Submodule F (U × Y)) :
    (∃ L R, Fiber A B M L R ∧ ker L = K ∧ range R = J) ↔
    bracket A B = inner M ∧
      ExactProfile (inl F U X) (LinearMap.fst F U Y) (stack A B) (row A B) M K J := by
  simp only [fiber_pinned,singular_profile (M := M) (D := stack A B) (E := row A B) (P := LinearMap.fst F U Y) (i := inl F U X) inl_injective,corner_product,inner]

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem same_orbit {L' : U × X →ₗ[F] U × U} {R' : U × U →ₗ[F] U × Y}
    (h : Fiber A B M L R) (h' : Fiber A B M L' R') :
    Gauge (stack A B) (row A B) L L' R R' ↔ ker L = ker L' ∧ range R = range R' :=
  gauge_iff (fiber_pinned.mp h) (fiber_pinned.mp h')

theorem transverse_image (hd : Function.Injective (stack A B)) (he : Function.Surjective (row A B)) :
    Completed A B M ↔ bracket A B = inner M ∧ rk M ≤ leftRank M + topRank M := by
  have hs := slack_exact A B
  rw [injective_rank hd,surjective_rank he] at hs
  rw [commutator_image,Boundary,ker_eq_bot.mpr hd,range_eq_top.mpr he,
    show slack A B = 0 by omega]
  simp

end Pinned
