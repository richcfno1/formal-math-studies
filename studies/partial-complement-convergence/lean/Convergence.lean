import Rank

noncomputable section
namespace Dispersion
open Finset


open Filter
open scoped Topology

variable {r : Seq} {x n m : ℕ}

def both (r : Seq) := settled (fun k => gap (evens r k))
def other (r : Seq) := settled (fun k => gap (odds r k))
def alpha (r : Seq) := angle (fun k => gap (evens r k))
def limit (r : Seq) := integrate (both r)
def second (r : Seq) := integrate (other r)

theorem R.dual (h : R r) : Dual (both r) (other r) :=
  ⟨fun x y => (h.paired.cross x y).1,fun x y => (h.paired.cross x y).2⟩

theorem R.cycle (h : R r) :
    R (limit r) ∧ R (second r) ∧ T (limit r) = second r ∧ T (second r) = limit r :=
  ⟨h.dual.regular,h.dual.flip.regular,h.dual.transpose,h.dual.flip.transpose⟩

theorem R.even_stable (h : R r) (w : (r 1)*n ≤ m) : Dispersion.evens r m n = limit r n := by
  have v : gap r 0 + 2 = r 1 := by
    have a := h.2.1 (Nat.zero_lt_succ 0)
    rw [gap,h.1,zero_add]
    change r 0 < r 1 at a
    rw [h.1] at a
    omega
  rw [(h.evens m).total n,limit,integrate]
  refine congrArg (fun k => n+1+k) (sum_congr rfl ?_)
  intro x hx
  apply h.paired.stableA
  change (gap r 0+2)*(x+1) ≤ m
  rw [v]
  exact (Nat.mul_le_mul_left _ (mem_range.mp hx)).trans w

theorem R.odd_stable (h : R r) (w : T r 1*n ≤ m) : Dispersion.odds r m n = second r n := by
  have v : gap (T r) 0 + 2 = T r 1 := by
    have a := h.transpose.2.1 (Nat.zero_lt_succ 0)
    rw [gap,h.transpose.1,zero_add]
    change T r 0 < T r 1 at a
    rw [h.transpose.1] at a
    omega
  rw [(h.odds m).total n,second,integrate]
  refine congrArg (fun k => n+1+k) (sum_congr rfl ?_)
  intro x hx
  apply h.paired.stableB
  change (gap (T r) 0+2)*(x+1) ≤ m
  rw [v]
  exact (Nat.mul_le_mul_left _ (mem_range.mp hx)).trans w

theorem R.even_tendsto (h : R r) :
    Tendsto (fun m : ℕ => (T^[2*m]) r) atTop (𝓝 (limit r)) :=
  tendsto_pi_nhds.mpr (fun n => tendsto_nhds_of_eventually_eq
    (eventually_atTop.mpr ⟨r 1*n,fun _ w => h.even_stable w⟩))

theorem R.odd_tendsto (h : R r) :
    Tendsto (fun m : ℕ => (T^[2*m+1]) r) atTop (𝓝 (second r)) := by
  apply tendsto_pi_nhds.mpr
  intro n
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop (T r 1*n)] with m hm
  rw [Function.iterate_succ_apply']
  exact h.odd_stable hm

theorem R.shape (h : R r) :
    0 < alpha r ∧
    ((limit r = rank (alpha r) ∧ second r = leftRank (alpha r)⁻¹) ∨
    (limit r = leftRank (alpha r) ∧ second r = rank (alpha r)⁻¹)) := by
  have a : 0 < alpha r := h.paired.pos
  refine ⟨a,?_⟩
  rcases h.paired.interpret with u|u
  · have v : limit r = rank (alpha r) := congrArg integrate u
    exact Or.inl ⟨v,by rw [← h.cycle.2.2.1,v,rank_T a]⟩
  have v : limit r = leftRank (alpha r) := congrArg integrate u
  exact Or.inr ⟨v,by rw [← h.cycle.2.2.1,v,leftRank_T a]⟩

def Conjecture55 : Prop := ∀ r : Seq, R r →
  ∃ θ : ℝ, 0 < θ ∧
    (Tendsto (fun m : ℕ => (T^[2*m]) r) atTop (𝓝 (rank θ)) ∨
     Tendsto (fun m : ℕ => (T^[2*m]) r) atTop (𝓝 (leftRank θ)))

theorem convergence : Conjecture55 := by
  intro r h
  refine ⟨alpha r,h.shape.1,?_⟩
  rcases h.shape.2 with u|u
  · exact Or.inl (u.1 ▸ h.even_tendsto)
  exact Or.inr (u.1 ▸ h.even_tendsto)

theorem fixed_iff (h : R r) :
    T (T r) = r ↔ ∃ θ : ℝ, 0 < θ ∧ (r = rank θ ∨ r = leftRank θ) := by
  constructor
  · intro t
    have w (m : ℕ) : evens r m = r := by
      induction m with
      | zero => rfl
      | succ m ih => rw [next,odds,ih,t]
    have v : r = limit r := by
      funext n
      have u := h.even_stable (n := n) (le_refl _)
      rw [w] at u
      exact u
    refine ⟨alpha r,h.shape.1,?_⟩
    rcases h.shape.2 with a|a
    · exact Or.inl (v.trans a.1)
    exact Or.inr (v.trans a.1)
  rintro ⟨θ,t,rfl|rfl⟩
  · rw [rank_T t,leftRank_T (inv_pos.mpr t),inv_inv]
  rw [leftRank_T t,rank_T (inv_pos.mpr t),inv_inv]

end Dispersion
