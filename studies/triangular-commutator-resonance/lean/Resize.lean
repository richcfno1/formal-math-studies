import Complete

noncomputable section
namespace Pinned
open Module Submodule LinearMap
variable {F U V W X Y : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

def Same (i : U →ₗ[F] X) (P : Y →ₗ[F] V) (M N : X →ₗ[F] Y) : Prop :=
  N.comp i = M.comp i ∧ P.comp N = P.comp M

def Ranks (i : U →ₗ[F] X) (P : Y →ₗ[F] V) (M : X →ₗ[F] Y) (a : ℕ) : Prop :=
  rk (M.comp i) + rk (P.comp M) ≤ a + rk ((P.comp M).comp i) ∧
    a + rk i ≤ finrank F X + rk (M.comp i) ∧ a ≤ rk (P.comp M) + dim (ker P)

variable {i : U →ₗ[F] X} {P : Y →ₗ[F] V} {M N Z : X →ₗ[F] Y}

theorem same_trans (h : Same i P M N) (g : Same i P N Z) : Same i P M Z :=
  ⟨g.1.trans h.1,g.2.trans h.2⟩

theorem same_ranks (h : Same i P M N) (a : ℕ) : Ranks i P M a ↔ Ranks i P N a := by
  unfold Ranks
  rw [h.1,h.2]

variable [FiniteDimensional F Y]

theorem add_rank (M N : X →ₗ[F] Y) : rk (M+N) ≤ rk M + rk N := by
  have := dim_sup (range M) (range N)
  have := dim_le (range_add_le M N)
  unfold rk
  omega

theorem rank_diff (M N : X →ₗ[F] Y) : rk M ≤ rk N + rk (M-N) := by
  simpa only [add_sub_cancel] using add_rank N (M-N)

theorem diff_triangle (M N Z : X →ₗ[F] Y) : rk (M-Z) ≤ rk (M-N) + rk (N-Z) := by
  simpa only [sub_add_sub_cancel] using add_rank (M-N) (N-Z)

theorem diff_one {y : Y} (hy : y ≠ 0) (h : ∀ x, ∃ t : F, N x = M x + t • y) :
    rk (N-M) ≤ 1 ∧ rk (M-N) ≤ 1 := by
  have hh : dim (F ∙ y) = 1 := finrank_span_singleton hy
  have h₁ : range (N-M) ≤ F ∙ y := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨t,ht⟩ := h x
    exact mem_span_singleton.mpr ⟨t,by simp [ht]⟩
  have h₂ : range (M-N) ≤ F ∙ y := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨t,ht⟩ := h x
    exact mem_span_singleton.mpr ⟨-t,by simp [ht]⟩
  exact ⟨(dim_le h₁).trans hh.le,(dim_le h₂).trans hh.le⟩

theorem meets_rank (i : U →ₗ[F] X) (P : Y →ₗ[F] V) (M : X →ₗ[F] Y) :
    rk (M.comp i) + rk (P.comp M) ≤ rk M + rk ((P.comp M).comp i) := by
  have h1 := rank_product (M.comp i) P
  rw [← LinearMap.comp_assoc] at h1
  have := rank_product M P
  have := dim_le (inf_le_inf (show range (M.comp i) ≤ range M from
    by rintro _ ⟨x,rfl⟩; exact mem_range_self M _) (le_refl (ker P)))
  omega

theorem lower_rank (h : rk (M.comp i) + rk (P.comp M) < rk M + rk ((P.comp M).comp i)) :
    ∃ N, Same i P M N ∧ rk N + 1 = rk M ∧ rk (M-N) ≤ 1 := by
  have hn : ¬ (range M ⊓ ker P) ≤ range (M.comp i) := by
    intro hg
    have h1 := rank_product (M.comp i) P
    rw [← LinearMap.comp_assoc] at h1
    have := rank_product M P
    have := dim_le (le_inf hg inf_le_right : range M ⊓ ker P ≤ range (M.comp i) ⊓ ker P)
    omega
  obtain ⟨y,⟨hy,hp⟩,hn'⟩ := not_le_iff_exists_mem_notMem.mp hn
  obtain ⟨f,hf,hz⟩ := zero_on hn'
  let g := (f y)⁻¹ • f
  have he : g y = 1 := inv_mul_cancel₀ hf
  let N := M - (g.comp M).smulRight y
  have eq (x) : N x = M x - g (M x) • y := rfl
  have hh : range N < range M := by
    refine ⟨?_,fun hg => ?_⟩
    · rintro _ ⟨x,rfl⟩
      exact (range M).sub_mem (mem_range_self M x) ((range M).smul_mem _ hy)
    obtain ⟨x,hx⟩ := hg hy
    have : g (N x) = 0 := by rw [eq,map_sub,map_smul,he,smul_eq_mul,mul_one,sub_self]
    rw [hx,he] at this
    exact one_ne_zero this
  have h₀ : y ≠ 0 := fun hy' => hn' (hy' ▸ (range (M.comp i)).zero_mem)
  have h₁ := (diff_one (M := M) (N := N) h₀ (fun x =>
    ⟨-g (M x),by rw [eq,neg_smul,sub_eq_add_neg]⟩)).2
  have h₂ : rk N < rk M := dim_lt hh
  have := rank_diff M N
  refine ⟨N,⟨?_,?_⟩,by omega,h₁⟩
  · ext u
    have h0 : f (M (i u)) = 0 := hz _ (mem_range_self (M.comp i) u)
    simp [eq,g,h0]
  · ext x
    simp [eq,mem_ker.mp hp]

variable [FiniteDimensional F X]

theorem ranks_necessary (h : Same i P M N) : Ranks i P M (rk N) := by
  apply (same_ranks h _).mpr
  have := rank_product N P
  have := dim_le (inf_le_right : range N ⊓ ker P ≤ ker P)
  have := sylvester i N
  exact ⟨meets_rank ..,by omega,by omega⟩

theorem raise_rank (h₁ : rk M + rk i < finrank F X + rk (M.comp i))
    (h₂ : rk M < rk (P.comp M) + dim (ker P)) :
    ∃ N, Same i P M N ∧ rk N = rk M + 1 ∧ rk (M-N) ≤ 1 := by
  have hx : ¬ ker M ≤ range i := by
    intro h
    have he := rank_product i M
    rw [inf_eq_right.mpr h] at he
    have := nullity M
    omega
  have hy : ¬ ker P ≤ range M := by
    intro h
    have he := rank_product M P
    rw [inf_eq_right.mpr h] at he
    omega
  obtain ⟨x,hx,hn⟩ := not_le_iff_exists_mem_notMem.mp hx
  obtain ⟨y,hy,hn'⟩ := not_le_iff_exists_mem_notMem.mp hy
  obtain ⟨N,hk,he,hg⟩ := rank_bump M (range i) hx hn hn'
  have h₀ : y ≠ 0 := fun hy' => hn' (hy' ▸ (range M).zero_mem)
  obtain ⟨h3,h4⟩ := diff_one h₀ hg
  have := nullity N
  have := nullity M
  have := dim_lt hk
  have := rank_diff N M
  refine ⟨N,⟨?_,?_⟩,by omega,h4⟩
  · ext u
    exact he _ (mem_range_self i u)
  · ext x
    obtain ⟨t,ht⟩ := hg x
    simp [ht,mem_ker.mp hy]

end Pinned
