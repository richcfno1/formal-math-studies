import Outliers
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Fintype.Sigma

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

abbrev Channel := Σ i : S, Σ a : (J i).toFinset, Fin ((J i).count a.val)

def observe : degreeLT ℝ d →ₗ[ℝ] (Channel J S → ℝ) :=
  LinearMap.pi fun j =>
    ((lcoeff ℝ j.2.2.val).comp (taylor j.2.1.val)).domRestrict _

theorem observed (u : degreeLT ℝ d) (j : Channel J S) :
    observe J d S u j = display u.val j.2.1.val j.2.2.val := rfl

theorem nullspace (u : degreeLT ℝ d) :
    observe J d S u = 0 ↔ ∀ i ∈ S, muted (J i) u.val := by
  constructor
  · intro h i hi a k hk
    have ha := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (lt_of_le_of_lt
      (Nat.zero_le k) hk))
    exact congrFun h ⟨⟨i,hi⟩,⟨a,ha⟩,⟨k,hk⟩⟩
  intro h
  funext j
  exact h _ j.1.property _ _ j.2.2.isLt

theorem linear_recovery (hr : d ≤ reach J S) :
    ∃ L : (Channel J S → ℝ) →ₗ[ℝ] degreeLT ℝ d, ∀ u, L (observe J d S u) = u := by
  have hk : (observe J d S).ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    have he := (nullspace J d S u).mp hu
    change u = 0
    apply Subtype.ext
    change u.val = 0
    by_contra hn
    have hd := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp u.property)
    exact hd.not_ge (hr.trans (rank_bound J S _ hn he))
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  exact ⟨L,fun u => DFunLike.congr_fun hL u⟩

theorem embed (p : Signal) (h : p.natDegree < d) : p ∈ degreeLT ℝ d := by
  by_cases e : p = 0
  · rw [e]; exact Submodule.zero_mem _
  exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt e).mp h)

end Herald
