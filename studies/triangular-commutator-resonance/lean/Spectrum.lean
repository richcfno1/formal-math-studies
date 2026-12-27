import Bridge

noncomputable section
namespace Pinned
open Module Submodule LinearMap
variable {F U V W X Y : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]
variable [FiniteDimensional F U] [FiniteDimensional F V] [FiniteDimensional F W]
  [FiniteDimensional F X] [FiniteDimensional F Y]

theorem fill (A B : Submodule F X) (h : A ≤ B) (n : ℕ) (ha : dim A ≤ n) (hb : n ≤ dim B) :
    ∃ C, A ≤ C ∧ C ≤ B ∧ dim C = n := by
  induction n,ha using Nat.le_induction with
  | base => exact ⟨A,le_rfl,h,rfl⟩
  | succ m _ ih =>
    obtain ⟨S,hS,hs,he⟩ := ih (by omega)
    have hn : ¬ B ≤ S := fun hg => by have := dim_le hg; omega
    obtain ⟨x,hx,hnx⟩ := not_le_iff_exists_mem_notMem.mp hn
    refine ⟨S ⊔ F ∙ x,hS.trans le_sup_left,sup_le hs ((span_singleton_le_iff_mem ..).mpr hx),?_⟩
    unfold dim at *
    rw [finrank_sup_span_singleton hnx,he]

theorem dim_sup (A B : Submodule F X) :
    dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B := finrank_sup_add_finrank_inf_eq A B

omit [FiniteDimensional F X] in
theorem dim_top : dim (⊤ : Submodule F X) = finrank F X := finrank_top F X

omit [FiniteDimensional F X] in
theorem dim_bot : dim (⊥ : Submodule F X) = 0 := by simp [dim]

theorem dim_bound (S : Submodule F X) : dim S ≤ finrank F X :=
  (dim_le (le_top : S ≤ ⊤)).trans dim_top.le

variable {i : U →ₗ[F] X} {P : Y →ₗ[F] V} {M : X →ₗ[F] Y}

omit [FiniteDimensional F X] [FiniteDimensional F U] in
theorem injective_rank (hi : Function.Injective i) : rk i = finrank F U :=
  finrank_range_of_inj hi

omit [FiniteDimensional F Y] [FiniteDimensional F V] in
theorem surjective_rank (hp : Function.Surjective P) : rk P = finrank F V := by
  rw [rk,range_eq_top.mpr hp,dim_top]

omit [FiniteDimensional F V] [FiniteDimensional F X] in
theorem least_image (hp : Function.Surjective P) (M : X →ₗ[F] Y) :
    ∃ J, range M ≤ J ∧ J.map P = ⊤ ∧ dim J + rk (P.comp M) = finrank F V + rk M := by
  obtain ⟨N,hn⟩ := (range M ⊔ ker P).exists_isCompl
  refine ⟨range M ⊔ N,le_sup_left,?_,?_⟩
  · have h := congrArg (Submodule.map P) hn.sup_eq_top
    have hz : (ker P).map P = ⊥ := by
      exact eq_bot_iff.mpr (by rintro _ ⟨v,hv,rfl⟩; exact mem_ker.mp hv)
    simpa [hz,Submodule.map_sup,Submodule.map_top,range_eq_top.mpr hp] using h
  · have h1 := dim_sup (range M ⊔ ker P) N
    rw [hn.sup_eq_top,hn.inf_eq_bot,dim_top,dim_bot] at h1
    have h2 := dim_sup (range M) N
    rw [(hn.disjoint.mono_left le_sup_left).eq_bot,dim_bot] at h2
    have h3 := dim_sup (range M) (ker P)
    have h4 := nullity P
    rw [rk,range_eq_top.mpr hp,dim,finrank_top] at h4
    have h5 := rank_product M P
    unfold rk at *
    omega

omit [FiniteDimensional F U] [FiniteDimensional F Y] in
theorem kernel_options (hi : Function.Injective i) (M : X →ₗ[F] Y) (a : ℕ) :
    (∃ K, K ≤ ker M ∧ Disjoint (range i) K ∧ dim K + a = finrank F X) ↔
    a ≤ finrank F X ∧ finrank F U + rk M ≤ a + rk (M.comp i) := by
  have ht := rank_product i M
  rw [injective_rank hi,inf_comm] at ht
  have := nullity M
  constructor
  · rintro ⟨K,hk,hg,he⟩
    have h1 := dim_sup (ker M ⊓ range i) K
    rw [(hg.mono_left inf_le_right).eq_bot,dim_bot] at h1
    have := dim_le (sup_le inf_le_left hk : ker M ⊓ range i ⊔ K ≤ ker M)
    omega
  · rintro ⟨ha,hb⟩
    obtain ⟨D,hd,hg,hD⟩ := disjoint_max (ker M) (range i)
    obtain ⟨K,_,hK,he⟩ := fill ⊥ D bot_le (finrank F X - a)
      (by rw [dim_bot]; omega) (by omega)
    exact ⟨K,hK.trans hd,hg.mono_right hK,by omega⟩

omit [FiniteDimensional F X] [FiniteDimensional F V] in
theorem image_options (hp : Function.Surjective P) (M : X →ₗ[F] Y) (b : ℕ) :
    (∃ J, range M ≤ J ∧ J.map P = ⊤ ∧ dim J = b) ↔
    b ≤ finrank F Y ∧ finrank F V + rk M ≤ b + rk (P.comp M) := by
  constructor
  · rintro ⟨J,hj,he,rfl⟩
    have h₁ := rank_image P J
    rw [he,dim_top] at h₁
    have := rank_product M P
    have := dim_le (inf_le_inf hj (le_refl (ker P)))
    exact ⟨dim_bound _,by omega⟩
  · rintro ⟨h1,h2⟩
    obtain ⟨D,hd,hg,hD⟩ := least_image hp M
    obtain ⟨J,hJ,_,he⟩ := fill D ⊤ le_top b (by omega) (by rw [dim_top]; exact h1)
    exact ⟨J,hd.trans hJ,top_unique (hg.ge.trans (Submodule.map_mono hJ)),he⟩

/-- The complete lattice point region for the two factor ranks. -/
def Region (i : U →ₗ[F] X) (P : Y →ₗ[F] V) (M : X →ₗ[F] Y) (c a b : ℕ) : Prop :=
  a ≤ finrank F X ∧ b ≤ finrank F Y ∧
  finrank F U + rk M ≤ a + rk (M.comp i) ∧
  finrank F V + rk M ≤ b + rk (P.comp M) ∧ a + b ≤ c + rk M

omit [FiniteDimensional F U] [FiniteDimensional F V] in
theorem rank_spectrum {D : U →ₗ[F] W} {E : W →ₗ[F] V}
    (hi : Function.Injective i) (hp : Function.Surjective P)
    (hd : Function.Injective D) (he : Function.Surjective E)
    (hc : E.comp D = (P.comp M).comp i) (a b : ℕ) :
    (∃ L R, PinnedPair i P D E M L R ∧ rk L = a ∧ rk R = b) ↔
    Region i P M (finrank F W) a b := by
  constructor
  · rintro ⟨L,R,h,rfl,rfl⟩
    obtain ⟨hK,hk,hJ,hp',hg⟩ := profile_necessary hd he h
    obtain ⟨h1,h2⟩ := (kernel_options hi M (rk L)).mp
      ⟨_,hK,hk,by rw [add_comm]; exact nullity L⟩
    obtain ⟨h3,h4⟩ := (image_options hp M (rk R)).mp ⟨_,hJ,hp',rfl⟩
    exact ⟨h1,h3,h2,h4,by rw [← h.2.2]; exact sylvester L R⟩
  · rintro ⟨h1,h2,h3,h4,h5⟩
    obtain ⟨K,hK,hk,ek⟩ := (kernel_options hi M a).mpr ⟨h1,h3⟩
    obtain ⟨J,hJ,hj,ej⟩ := (image_options hp M b).mpr ⟨h2,h4⟩
    obtain ⟨L,R,h,hl,hr⟩ := (pinned_profile hi hd he hc K J).mpr
      ⟨hK,hk,hJ,hj,by omega⟩
    have := nullity L
    rw [hl] at this
    exact ⟨L,R,h,by omega,by rw [rk,hr,ej]⟩

end Pinned
