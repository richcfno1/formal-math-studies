import Resize
import Border

noncomputable section
namespace Pinned
open Module Submodule LinearMap
variable {F U V W X Y : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

variable {i : U →ₗ[F] X} {P : Y →ₗ[F] V} {M N : X →ₗ[F] Y}
  [FiniteDimensional F X] [FiniteDimensional F Y]

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem same_self (i : U →ₗ[F] X) (P : Y →ₗ[F] V) (M : X →ₗ[F] Y) :
    Same i P M M := ⟨rfl,rfl⟩

theorem resize {a : ℕ} (h : Ranks i P M a) :
    ∃ N, Same i P M N ∧ rk N = a ∧
      rk (M-N) ≤ (rk M - a) + (a - rk M) := by
  suffices ∀ n : ℕ, rk M ≤ a + n → a ≤ rk M + n →
      ∃ N, Same i P M N ∧ rk N = a ∧ rk (M-N) ≤ (rk M - a) + (a - rk M)
    from this (rk M + a) (by omega) (by omega)
  intro n
  induction n generalizing M with
  | zero =>
    intro h1 h2
    refine ⟨M,same_self ..,by omega,?_⟩
    rw [sub_self,rk,range_zero,dim_bot]; omega
  | succ n ih =>
    intro h1 h2
    rcases lt_trichotomy a (rk M) with hs|he|ht
    · obtain ⟨T,hT,et,hb⟩ := lower_rank (M := M) (i := i) (P := P)
        (by unfold Ranks at h; omega)
      obtain ⟨N,hN,en,hg⟩ := ih ((same_ranks hT a).mp h) (by omega) (by omega)
      have := diff_triangle M T N
      exact ⟨N,same_trans hT hN,en,by omega⟩
    · exact ⟨M,same_self ..,he.symm,by rw [sub_self,rk,range_zero,dim_bot]; omega⟩
    · obtain ⟨T,hT,et,hb⟩ := raise_rank (M := M) (i := i) (P := P)
        (by unfold Ranks at h; omega) (by unfold Ranks at h; omega)
      obtain ⟨N,hN,en,hg⟩ := ih ((same_ranks hT a).mp h) (by omega) (by omega)
      have := diff_triangle M T N
      exact ⟨N,same_trans hT hN,en,by omega⟩

variable [FiniteDimensional F U]

def Fixed (M N : U × X →ₗ[F] U × Y) :=
  Same (inl F U X) (LinearMap.fst F U Y) M N

def limitRank (A B : U →ₗ[F] U) (M : U × X →ₗ[F] U × Y) :=
  leftRank M + topRank M + slack A B

variable {A B : U →ₗ[F] U} {Z T : U × X →ₗ[F] U × Y}

omit [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F U] in
theorem fixed_image (h : Fixed Z T) :
    Boundary A B T ↔ Boundary A B Z := by
  simp only [Boundary,inner,h.1,h.2]

omit [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F U] in
theorem fixed_limit (A B : U →ₗ[F] U) (h : Fixed Z T) :
    limitRank A B T = limitRank A B Z := by
  simp only [limitRank,leftRank,topRank,h.1,h.2]

theorem attainable_rank (a k : ℕ) :
    (∃ N, Fixed Z N ∧ Completed A B N ∧ rk N = a ∧ rk (Z-N) ≤ k) ↔
    Boundary A B Z ∧ Ranks (inl F U X) (LinearMap.fst F U Y) Z a ∧
    a ≤ limitRank A B Z ∧ (rk Z - a) + (a - rk Z) ≤ k := by
  constructor
  · rintro ⟨N,hg,h,rfl,he⟩
    obtain ⟨hb,ht⟩ := commutator_image.mp h
    refine ⟨(fixed_image hg).mp hb,ranks_necessary hg,(fixed_limit A B hg) ▸ ht,?_⟩
    have := rank_diff Z N
    have hn := rank_diff N Z
    have e : rk (N-Z) = rk (Z-N) := by
      rw [← neg_sub Z N,rk,range_neg,rk]
    omega
  · rintro ⟨hb,hg,h₁,h₂⟩
    obtain ⟨N,hN,he,ht⟩ := resize hg
    refine ⟨N,hN,commutator_image.mpr ⟨(fixed_image hN).mpr hb,?_⟩,he,ht.trans h₂⟩
    change rk N ≤ limitRank A B N
    rw [he,fixed_limit A B hN]
    exact h₁

/-- Only the previously unpinned corner may change. -/
theorem repair_test (k : ℕ) :
    (∃ N, Fixed Z N ∧ Completed A B N ∧ rk (Z-N) ≤ k) ↔
    Boundary A B Z ∧ rk Z ≤ limitRank A B Z + k := by
  constructor
  · rintro ⟨N,hN,hg,ht⟩
    obtain ⟨h₁,_,h₂,_⟩ := (attainable_rank (rk N) k).mp ⟨N,hN,hg,rfl,ht⟩
    have := rank_diff Z N
    exact ⟨h₁,by omega⟩
  · rintro ⟨hb,hk⟩
    let a := min (rk Z) (limitRank A B Z)
    have hr := ranks_necessary (same_self (inl F U X) (LinearMap.fst F U Y) Z)
    have ha : Ranks (inl F U X) (LinearMap.fst F U Y) Z a := by
      simp only [Ranks,a,limitRank,leftRank,topRank] at hr ⊢
      omega
    obtain ⟨N,hN,hg,_,ht⟩ := (attainable_rank a k).mpr
      ⟨hb,ha,min_le_right ..,by unfold a; omega⟩
    exact ⟨N,hN,hg,ht⟩

end Pinned
