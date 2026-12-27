import Surgery

noncomputable section
namespace Pinned
open Module Submodule LinearMap
variable {F U V W X Y : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

variable {L : X →ₗ[F] W} {E : W →ₗ[F] V} {P : Y →ₗ[F] V}
  {M : X →ₗ[F] Y} {J : Submodule F Y}

theorem seed_right (hc : E.comp L = P.comp M) (hk : ker L ≤ ker M)
    (hj : range M ≤ J) (hp : J.map P = ⊤) :
    ∃ R : W →ₗ[F] Y, R.comp L = M ∧ P.comp R = E ∧ range R ≤ J := by
  obtain ⟨g,hg,hj'⟩ := split_section P J hp
  obtain ⟨s,hs⟩ := pseudo_inverse L
  have h1 (x) : M (s (L x)) = M x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact mem_ker.mp (hk (mem_ker.mpr (by rw [map_sub,hs,sub_self])))
  have h2 (x) : E (L x) = P (M x) := DFunLike.congr_fun hc x
  refine ⟨M.comp s + g.comp (E - (P.comp M).comp s),?_,?_,?_⟩
  · ext x
    simp [h1,h2]
  · ext w
    simp [hg]
  · rintro _ ⟨w,rfl⟩
    exact J.add_mem (hj (mem_range_self M (s w))) (hj' _)

variable [FiniteDimensional F W] [FiniteDimensional F Y]

theorem exact_right (he : Function.Surjective E) (hc : E.comp L = P.comp M)
    (hk : ker L ≤ ker M) (hj : range M ≤ J) (hp : J.map P = ⊤)
    (hb : rk L + dim J ≤ finrank F W + rk M) :
    ∃ R : W →ₗ[F] Y, R.comp L = M ∧ P.comp R = E ∧ range R = J := by
  obtain ⟨R,⟨hl,hr,hJ⟩,hbest⟩ := best_rank
    (fun R => R.comp L = M ∧ P.comp R = E ∧ range R ≤ J) (seed_right hc hk hj hp)
  refine ⟨R,hl,hr,?_⟩
  by_contra hh
  have hlt : rk R < dim J := dim_lt (lt_of_le_of_ne hJ hh)
  have hn : ¬ ker R ≤ range L := by
    intro h
    have hv := rank_product L R
    rw [hl,inf_eq_right.mpr h] at hv
    have := nullity R
    omega
  obtain ⟨x,hx,hno⟩ := not_le_iff_exists_mem_notMem.mp hn
  obtain ⟨z,hz,hnz⟩ := not_le_iff_exists_mem_notMem.mp
    (show ¬ J ≤ range R from fun h => hh (le_antisymm hJ h))
  obtain ⟨w,hw⟩ := he (P z)
  have h₁ : P (R w) = P z := (DFunLike.congr_fun hr w).trans hw
  have h₂ : z - R w ∉ range R := fun h => hnz
    (by simpa using (range R).add_mem h (mem_range_self R w))
  obtain ⟨B,hB,hg,hw'⟩ := rank_bump R _ hx hno h₂
  refine hbest B ⟨?_,?_,?_⟩ hB
  · ext v
    exact (hg _ (mem_range_self L v)).trans (DFunLike.congr_fun hl v)
  · ext v
    obtain ⟨t,ht⟩ := hw' v
    rw [comp_apply,ht,map_add,map_smul,map_sub,h₁,sub_self,smul_zero,add_zero]
    exact DFunLike.congr_fun hr v
  · rintro _ ⟨v,rfl⟩
    obtain ⟨t,ht⟩ := hw' v
    rw [ht]
    exact J.add_mem (hJ (mem_range_self R v))
      (J.smul_mem t (J.sub_mem hz (hJ (mem_range_self R w))))

/-- Fix the restrictions of both factors on opposite sides of the product. -/
def PinnedPair (i : U →ₗ[F] X) (P : Y →ₗ[F] V) (D : U →ₗ[F] W)
    (E : W →ₗ[F] V) (M : X →ₗ[F] Y) (L : X →ₗ[F] W) (R : W →ₗ[F] Y) : Prop :=
  L.comp i = D ∧ P.comp R = E ∧ R.comp L = M

def Profile (i : U →ₗ[F] X) (P : Y →ₗ[F] V) (M : X →ₗ[F] Y)
    (K : Submodule F X) (J : Submodule F Y) (capacity : ℕ) : Prop :=
  K ≤ ker M ∧ Disjoint (range i) K ∧ range M ≤ J ∧ J.map P = ⊤ ∧
    finrank F X + dim J ≤ capacity + rk M + dim K

variable [FiniteDimensional F X]
variable {i : U →ₗ[F] X} {D : U →ₗ[F] W}

omit [FiniteDimensional F Y] in
theorem profile_necessary (hd : Function.Injective D) (he : Function.Surjective E)
    {R : W →ₗ[F] Y} (h : PinnedPair i P D E M L R) :
    Profile i P M (ker L) (range R) (finrank F W) := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨?_,disjoint_def.mpr ?_,?_,?_,?_⟩
  · intro x hx
    simp [mem_ker.mp hx]
  · rintro _ ⟨u,rfl⟩ hu
    have h0 : u = 0 := hd ((mem_ker.mp hu).trans (map_zero (L.comp i)).symm)
    rw [h0,map_zero]
  · rintro _ ⟨x,rfl⟩
    exact mem_range_self R (L x)
  · rw [← range_comp,range_eq_top.mpr he]
  · have := sylvester L R
    have := nullity L
    change finrank F X + rk R ≤ _
    omega

theorem profile_sufficient (hi : Function.Injective i) (hd : Function.Injective D)
    (he : Function.Surjective E) (hc : E.comp D = (P.comp M).comp i)
    {K : Submodule F X} (h : Profile i P M K J (finrank F W)) :
    ∃ L R, PinnedPair i P D E M L R ∧ ker L = K ∧ range R = J := by
  obtain ⟨hK,hk,hJ,hp,hb⟩ := h
  have hr : rk E = finrank F V := by rw [rk,range_eq_top.mpr he,dim,finrank_top]
  have hm : finrank F V + rk M ≤ dim J + rk (P.comp M) := by
    have h₁ := rank_image P J
    rw [hp,dim,finrank_top] at h₁
    have h₂ := rank_product M P
    have := dim_le (inf_le_inf hJ (le_refl (ker P)))
    omega
  obtain ⟨L,hl,hr',e⟩ := exact_left hi hd he hc (hK.trans (ker_le_ker_comp M P)) hk (by
    have := nullity E
    have := nullity (P.comp M)
    omega)
  obtain ⟨R,h1,h2,h3⟩ := exact_right he hr' (e ▸ hK) hJ hp (by
    have := nullity L
    rw [e] at this
    omega)
  exact ⟨L,R,⟨hl,h2,h1⟩,e,h3⟩

theorem pinned_profile (hi : Function.Injective i) (hd : Function.Injective D)
    (he : Function.Surjective E) (hc : E.comp D = (P.comp M).comp i)
    (K : Submodule F X) (J : Submodule F Y) :
    (∃ L R, PinnedPair i P D E M L R ∧ ker L = K ∧ range R = J) ↔
    Profile i P M K J (finrank F W) := by
  constructor
  · rintro ⟨_,_,h,rfl,rfl⟩
    exact profile_necessary hd he h
  exact profile_sufficient hi hd he hc

end Pinned
