import Cuts

noncomputable section
namespace Pinned
open Module Submodule LinearMap
variable {F U V W X Y : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

/-- A rank-one correction strictly removes kernel directions whenever
its input and output witnesses avoid the specified subspaces. -/
theorem rank_bump (A : X →ₗ[F] Y) (S : Submodule F X) {x : X} {y : Y}
    (hx : x ∈ ker A) (hs : x ∉ S) (hy : y ∉ range A) :
    ∃ B : X →ₗ[F] Y, ker B < ker A ∧ (∀ v ∈ S, B v = A v) ∧
      ∀ v, ∃ t : F, B v = A v + t • y := by
  obtain ⟨f,hf,hg⟩ := zero_on hs
  let B := A + f.smulRight y
  have h1 (v : X) : B v = A v + f v • y := rfl
  have h2 (v : X) (hv : v ∈ ker B) : f v = 0 := by
    by_contra he
    apply hy
    rw [mem_ker,h1] at hv
    refine ⟨(f v)⁻¹ • (-v), ?_⟩
    rw [map_smul,map_neg,eq_neg_of_add_eq_zero_left hv]
    simp [inv_smul_smul₀ he]
  refine ⟨B, ⟨?_,fun h => hf (h2 x (h hx))⟩, ?_, fun v => ⟨f v,h1 v⟩⟩
  · intro v hv
    have := h2 v hv
    simpa [mem_ker,h1,this] using hv
  · intro v hv
    rw [h1,hg v hv,zero_smul,add_zero]

variable [FiniteDimensional F X]

theorem best_rank (P : (X →ₗ[F] Y) → Prop) (h : ∃ L, P L) :
    ∃ L, P L ∧ ∀ B, P B → ¬ ker B < ker L := by
  classical
  have hx : ∃ n, ∃ L, P L ∧ dim (ker L) = n := h.elim (fun L hL => ⟨_,L,hL,rfl⟩)
  obtain ⟨L,hL,he⟩ := Nat.find_spec hx
  refine ⟨L,hL,fun B hb hh => ?_⟩
  have h1 := Nat.find_min' hx (show ∃ L, P L ∧ dim (ker L) = dim (ker B) from ⟨B,hb,rfl⟩)
  have h2 := dim_lt hh
  omega

variable {i : U →ₗ[F] X} {D : U →ₗ[F] W} {E : W →ₗ[F] V}
  {H : X →ₗ[F] V} {K : Submodule F X}

omit [FiniteDimensional F X] in
theorem seed_left (hi : Function.Injective i) (he : Function.Surjective E)
    (hc : E.comp D = H.comp i) (ha : K ≤ ker H) (hk : Disjoint (range i) K) :
    ∃ L : X →ₗ[F] W, L.comp i = D ∧ E.comp L = H ∧ K ≤ ker L := by
  obtain ⟨a,h₁,h₂⟩ := project_away i K hi hk
  obtain ⟨s,hs⟩ := E.exists_rightInverse_of_surjective (range_eq_top.mpr he)
  have hr (v) : E (s v) = v := DFunLike.congr_fun hs v
  have hd (u) : E (D u) = H (i u) := DFunLike.congr_fun hc u
  refine ⟨D.comp a + s.comp (H - (H.comp i).comp a), ?_, ?_, ?_⟩
  · ext u
    simp [h₁]
  · ext x
    simp [hr,hd]
  · intro x hx
    have hh := mem_ker.mp (ha hx)
    simp [h₂ x hx,hh]

variable [FiniteDimensional F W]

theorem exact_left (hi : Function.Injective i) (hd : Function.Injective D)
    (he : Function.Surjective E) (hc : E.comp D = H.comp i)
    (ha : K ≤ ker H) (hk : Disjoint (range i) K)
    (hb : dim (ker H) ≤ dim K + dim (ker E)) :
    ∃ L : X →ₗ[F] W, L.comp i = D ∧ E.comp L = H ∧ ker L = K := by
  obtain ⟨L,⟨hl,hr,hK⟩,hbest⟩ := best_rank
    (fun L => L.comp i = D ∧ E.comp L = H ∧ K ≤ ker L) (seed_left hi he hc ha hk)
  refine ⟨L,hl,hr,?_⟩
  by_contra hh
  have hlt := dim_lt (lt_of_le_of_ne hK (Ne.symm hh))
  have hn : ¬ ker E ≤ range L := by
    intro h
    have hp := rank_product L E
    rw [hr,inf_eq_right.mpr h] at hp
    have := nullity H
    have := nullity L
    omega
  obtain ⟨y,hy,hny⟩ := not_le_iff_exists_mem_notMem.mp hn
  have hn' : ¬ ker L ≤ range i ⊔ K := by
    intro h
    apply hh
    refine le_antisymm (fun x hx => ?_) hK
    obtain ⟨_,⟨u,rfl⟩,k,hk',rfl⟩ := Submodule.mem_sup.mp (h hx)
    have hu : D u = 0 := by
      have h₁ : L (i u) = D u := DFunLike.congr_fun hl u
      simpa [mem_ker,map_add,h₁,mem_ker.mp (hK hk')] using hx
    simpa [hd (hu.trans (map_zero D).symm)] using hk'
  obtain ⟨x,hx,hno⟩ := not_le_iff_exists_mem_notMem.mp hn'
  obtain ⟨B,hB,hg,hw⟩ := rank_bump L _ hx hno hny
  refine hbest B ⟨?_,?_,?_⟩ hB
  · ext u
    exact (hg _ (mem_sup_left (mem_range_self i u))).trans (DFunLike.congr_fun hl u)
  · ext v
    obtain ⟨t,ht⟩ := hw v
    rw [comp_apply,ht,map_add,map_smul,mem_ker.mp hy,smul_zero,add_zero]
    exact DFunLike.congr_fun hr v
  · intro v hv
    rw [mem_ker,hg _ (mem_sup_right hv)]
    exact hK hv

end Pinned
