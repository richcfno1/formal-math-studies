import Intervals

noncomputable section
namespace Pinned
open Module Submodule LinearMap
variable {F U V W X Y : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]
variable {i : U →ₗ[F] X} {P : Y →ₗ[F] V}
  {D : U →ₗ[F] W} {E : W →ₗ[F] V} {M : X →ₗ[F] Y}

/-- The three consistency conditions involve no search for a completion. -/
def Agrees (i : U →ₗ[F] X) (P : Y →ₗ[F] V) (D : U →ₗ[F] W)
    (E : W →ₗ[F] V) (M : X →ₗ[F] Y) : Prop :=
  E.comp D = (P.comp M).comp i ∧ ker D ≤ ker (M.comp i) ∧ range (P.comp M) ≤ range E

def Spectrum (i : U →ₗ[F] X) (P : Y →ₗ[F] V) (D : U →ₗ[F] W)
    (E : W →ₗ[F] V) (M : X →ₗ[F] Y) (a b : ℕ) : Prop :=
  a + dim (ker D) ≤ finrank F X ∧ b ≤ rk E + dim (ker P) ∧
  rk D + rk M ≤ a + rk (M.comp i) ∧ rk E + rk M ≤ b + rk (P.comp M) ∧
  a + b ≤ finrank F W + rk M

def Capacity (i : U →ₗ[F] X) (P : Y →ₗ[F] V) (D : U →ₗ[F] W)
    (E : W →ₗ[F] V) (M : X →ₗ[F] Y) : Prop :=
  rk D + rk E + rk M ≤ finrank F W + rk (M.comp i) + rk (P.comp M)

theorem agrees_of_pinned {L : X →ₗ[F] W} {R : W →ₗ[F] Y}
    (h : PinnedPair i P D E M L R) : Agrees i P D E M := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨rfl,ker_le_ker_comp _ _,by rintro _ ⟨x,rfl⟩; exact mem_range_self _ (L x)⟩

variable [FiniteDimensional F W] [FiniteDimensional F U]
  [FiniteDimensional F X] [FiniteDimensional F Y]

theorem full_spectrum (hi : Function.Injective i) (hp : Function.Surjective P) (a b : ℕ) :
    (∃ L R, PinnedPair i P D E M L R ∧ rk L = a ∧ rk R = b) ↔
    Agrees i P D E M ∧ Spectrum i P D E M a b := by
  have := nullity D
  constructor
  · rintro ⟨L,R,h,rfl,rfl⟩
    have ha := agrees_of_pinned h
    obtain ⟨hK,hk,hJ,hj,hb⟩ := exact_necessary h
    obtain ⟨h1,h2⟩ := (singular_kernel hi ha.2.1 (rk L)).mp
      ⟨_,hK,hk,by rw [add_comm]; exact nullity L⟩
    obtain ⟨h3,h4⟩ := (singular_image hp ha.2.2 (rk R)).mp ⟨_,hJ,hj,rfl⟩
    exact ⟨ha,h1,h3,by omega,h4,by rw [← h.2.2]; exact sylvester L R⟩
  · rintro ⟨⟨hc,hk,hj⟩,h1,h2,h3,h4,h5⟩
    obtain ⟨K,hK,hki,ek⟩ := (singular_kernel hi hk a).mpr ⟨h1,by omega⟩
    obtain ⟨J,hJ,hjP,ej⟩ := (singular_image hp hj b).mpr ⟨h2,h4⟩
    obtain ⟨L,R,h,hl,hr⟩ := singular_sufficient hi hc
      (K := K) (J := J) ⟨hK,hki,hJ,hjP,by omega⟩
    have := nullity L
    rw [hl] at this
    exact ⟨L,R,h,by omega,by rw [rk,hr,ej]⟩

theorem minimum_ranks (hi : Function.Injective i) (ha : Agrees i P D E M)
    (hc : Capacity i P D E M) :
    Spectrum i P D E M (rk D + rk M - rk (M.comp i)) (rk E + rk M - rk (P.comp M)) := by
  have h1 := sylvester i M
  rw [injective_rank hi] at h1
  have := nullity D
  have := nullity (M.comp i)
  have := dim_le ha.2.1
  have : rk (P.comp M) ≤ rk E := finrank_mono ha.2.2
  have := rank_product M P
  have := dim_le (inf_le_right : range M ⊓ ker P ≤ ker P)
  unfold Spectrum
  unfold Capacity at hc
  omega

theorem product_test (hi : Function.Injective i) (hp : Function.Surjective P) :
    (∃ L R, PinnedPair i P D E M L R) ↔ Agrees i P D E M ∧ Capacity i P D E M := by
  constructor
  · rintro ⟨L,R,h⟩
    obtain ⟨ha,hb⟩ := (full_spectrum hi hp _ _).mp ⟨L,R,h,rfl,rfl⟩
    unfold Spectrum at hb
    exact ⟨ha,by unfold Capacity; omega⟩
  · rintro ⟨ha,hc⟩
    obtain ⟨L,R,h,_,_⟩ := (full_spectrum hi hp _ _).mpr ⟨ha,minimum_ranks hi ha hc⟩
    exact ⟨L,R,h⟩

end Pinned
