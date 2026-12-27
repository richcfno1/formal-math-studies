import Singular

noncomputable section
namespace Pinned
open Module Submodule LinearMap
variable {F U V W X Y : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

variable [FiniteDimensional F X]

theorem meet_fiber (A B I : Submodule F X) (hb : B ≤ A ⊓ I) (n : ℕ) :
    (∃ K ≤ A, K ⊓ I = B ∧ dim K = n) ↔
    dim B ≤ n ∧ n + dim (A ⊓ I) ≤ dim A + dim B := by
  constructor
  · rintro ⟨K,hk,rfl,rfl⟩
    have h := dim_sup K (A ⊓ I)
    rw [← inf_assoc,inf_eq_left.mpr hk] at h
    have := dim_le (sup_le hk inf_le_left : K ⊔ A ⊓ I ≤ A)
    exact ⟨dim_le inf_le_left,by omega⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨D,hd,hg,he⟩ := disjoint_max A I
    have ha : B ≤ A := hb.trans inf_le_left
    have hi : B ≤ I := hb.trans inf_le_right
    have h := dim_sup B D
    rw [(hg.mono_left hi).eq_bot,dim_bot] at h
    obtain ⟨K,hk,hK,ek⟩ := fill B (B ⊔ D) le_sup_left n h₁ (by omega)
    refine ⟨K,hK.trans (sup_le ha hd),le_antisymm ?_ (le_inf hk hi),ek⟩
    have hh : (B ⊔ D) ⊓ I = B := by
      rw [sup_inf_assoc_of_le D hi,hg.symm.eq_bot,sup_bot_eq]
    exact (inf_le_inf hK le_rfl).trans hh.le

theorem join_fiber (A B I : Submodule F X) (hb : A ⊔ I ≤ B) (n : ℕ) :
    (∃ J, A ≤ J ∧ J ⊔ I = B ∧ dim J = n) ↔
    n ≤ dim B ∧ dim B + dim A ≤ n + dim (A ⊔ I) := by
  constructor
  · rintro ⟨J,hj,rfl,rfl⟩
    have h := dim_sup J (A ⊔ I)
    rw [← sup_assoc,sup_eq_left.mpr hj] at h
    have := dim_le (le_inf hj le_sup_left : A ≤ J ⊓ (A ⊔ I))
    exact ⟨dim_le le_sup_left,by omega⟩
  · rintro ⟨h1,h2⟩
    obtain ⟨D,hd,hg,he⟩ := disjoint_max B (A ⊔ I)
    rw [inf_eq_right.mpr hb] at he
    have hh : A ⊔ D ≤ B := sup_le (le_sup_left.trans hb) hd
    have hr := dim_sup A D
    rw [(hg.mono_left le_sup_left).eq_bot,dim_bot] at hr
    obtain ⟨J,hj,hJ,ej⟩ := fill (A ⊔ D) B hh n (by omega) h1
    have h := dim_sup (A ⊔ I) D
    rw [hg.eq_bot,dim_bot] at h
    have heq : A ⊔ I ⊔ D = B := eq_of_le_of_finrank_le (sup_le hb hd)
      (show dim B ≤ dim (A ⊔ I ⊔ D) by omega)
    refine ⟨J,le_sup_left.trans hj,le_antisymm (sup_le hJ (le_sup_right.trans hb)) ?_,ej⟩
    rw [← heq,sup_right_comm]
    exact sup_le_sup hj le_rfl

variable {i : U →ₗ[F] X} {P : Y →ₗ[F] V}
  {D : U →ₗ[F] W} {E : W →ₗ[F] V} {M : X →ₗ[F] Y}
variable [FiniteDimensional F W] [FiniteDimensional F U] [FiniteDimensional F Y]

omit [FiniteDimensional F X] [FiniteDimensional F W] in
theorem projection_rank (P : Y →ₗ[F] V) (J : Submodule F Y) :
    dim (J ⊔ ker P) = dim (J.map P) + dim (ker P) := by
  have := rank_image P J
  have := dim_sup J (ker P)
  omega

omit [FiniteDimensional F W] [FiniteDimensional F Y] in
theorem singular_kernel (hi : Function.Injective i) (hk : ker D ≤ ker (M.comp i)) (a : ℕ) :
    (∃ K ≤ ker M, K.comap i = ker D ∧ dim K + a = finrank F X) ↔
      a + dim (ker D) ≤ finrank F X ∧ finrank F U + rk M ≤ a + rk (M.comp i) + dim (ker D) := by
  let B := (ker D).map i
  have hb : B ≤ ker M ⊓ range i := le_inf
    (map_le_iff_le_comap.mpr (by rwa [← ker_comp])) LinearMap.map_le_range
  have h₀ : dim B = dim (ker D) := by
    have he := rank_image i (ker D)
    rw [ker_eq_bot.mpr hi,inf_bot_eq,dim_bot,add_zero] at he
    exact he
  have h1 := rank_product i M
  rw [injective_rank hi,inf_comm] at h1
  have h2 := nullity M
  have hs (K : Submodule F X) : K.comap i = ker D ↔ K ⊓ range i = B := by
    constructor
    · intro e
      rw [inf_comm,← map_comap_eq,e]
    · intro e
      rw [← comap_map_eq_of_injective hi (comap i K),map_comap_eq,inf_comm,e]
      exact comap_map_eq_of_injective hi _
  constructor
  · rintro ⟨K,hK,he,hg⟩
    have := (meet_fiber _ _ _ hb _).mp ⟨K,hK,(hs K).mp he,rfl⟩
    omega
  · intro h
    obtain ⟨K,hK,he,hg⟩ := (meet_fiber _ _ _ hb (finrank F X - a)).mpr (by omega)
    exact ⟨K,hK,(hs K).mpr he,by omega⟩

omit [FiniteDimensional F X] [FiniteDimensional F W] in
theorem singular_image (hp : Function.Surjective P) (hj : range (P.comp M) ≤ range E)
    (b : ℕ) :
    (∃ J, range M ≤ J ∧ J.map P = range E ∧ dim J = b) ↔
      b ≤ rk E + dim (ker P) ∧ rk E + rk M ≤ b + rk (P.comp M) := by
  let B := (range E).comap P
  have hb : range M ⊔ ker P ≤ B :=
    sup_le (map_le_iff_le_comap.mp (by rwa [← range_comp])) (ker_le_comap _)
  have he : B.map P = range E := map_comap_eq_self (by rw [range_eq_top.mpr hp]; exact le_top)
  have h₀ := projection_rank P B
  rw [sup_eq_left.mpr (show ker P ≤ B from ker_le_comap P),he] at h₀
  have h₁ := projection_rank P (range M)
  rw [← range_comp] at h₁
  have hs (J : Submodule F Y) : J.map P = range E ↔ J ⊔ ker P = B := by
    constructor
    · intro e
      rw [← comap_map_eq,e]
    · intro e
      rw [← he,← e,Submodule.map_sup]
      have hz : (ker P).map P = ⊥ := eq_bot_iff.mpr (by rintro _ ⟨v,hv,rfl⟩; exact mem_ker.mp hv)
      rw [hz,sup_bot_eq]
  unfold rk
  constructor
  · rintro ⟨J,hJ,eh,ej⟩
    have := (join_fiber _ _ _ hb b).mp ⟨J,hJ,(hs J).mp eh,ej⟩
    omega
  · intro h
    obtain ⟨J,hJ,eh,ej⟩ := (join_fiber _ _ _ hb b).mpr (by omega)
    exact ⟨J,hJ,(hs J).mpr eh,ej⟩

end Pinned
