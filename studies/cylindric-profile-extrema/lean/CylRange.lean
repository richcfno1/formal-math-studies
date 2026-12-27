import CylExtrema

/-!
# Locating a strict comparison

Reflection of complementary arcs puts a strict potential inequality
in the first half-period. The argument applies to every comparable pair.
-/

namespace Cylinder
open Finset
variable {k h r t : ℕ} (A B : Profile k h)

theorem sum_rotate (f : ℕ → ℕ) (hf : ∀ i, f (i+k) = f i) (s : ℕ) :
    ∑ i ∈ range k, f (i+s) = ∑ i ∈ range k, f i := by
  have he := sum_range_add f s k
  rw [add_comm s k, sum_range_add] at he
  simp only [add_comm k, add_comm s, hf] at he
  omega

theorem mirror_rank (hr : r ≤ k) (_ht : t ≤ k+h) :
    rankCost A r t + (k*r + r*h) = rankCost A (k-r) (k+h-t) + k*t := by
  have he := sum_rotate (k := k) (fun i => k+h-t-arc A i (k-r))
    (fun i => by simp only [arc, gap_period]) r
  have ha : ∑ i ∈ range k, arc A i r = k*r + r*h := by
    simp [arc, sum_add_distrib, gap_sum]
  have hb : ∑ _i ∈ range k, t = k*t := by simp
  rw [rankCost, rankCost, ← ha, ← he, ← hb, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hg := gap_join A i r (k-r)
  rw [Nat.add_sub_of_le hr, show gaps A i k = h by simp [gaps,A.period]] at hg
  unfold arc
  omega

theorem mirror_cost (ht : t ≤ k+h) :
    (∑ r ∈ range k, rankCost A r t) + (∑ r ∈ range k, rankCost B r (k+h-t)) =
    (∑ r ∈ range k, rankCost B r t) + (∑ r ∈ range k, rankCost A r (k+h-t)) := by
  have htop (P : Profile k h) (u : ℕ) (hu : u ≤ k+h) : rankCost P k u = 0 := by
    exact sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (by simpa [arc,gaps,P.period] using hu)
  have eq (P : Profile k h) (u : ℕ) (hu : u ≤ k+h) :
      ∑ r ∈ range k, rankCost P r u = ∑ r ∈ range (k+1), rankCost P r u := by
    rw [sum_range_succ, htop P _ hu, add_zero]
  rw [eq A t ht, eq B t ht, eq B _ (Nat.sub_le _ _), eq A _ (Nat.sub_le _ _),
    ← sum_range_reflect (fun r => rankCost B r (k+h-t)),
    ← sum_range_reflect (fun r => rankCost A r (k+h-t)),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [Nat.add_sub_cancel]
  have hl := mirror_rank A (Nat.le_of_lt_succ (mem_range.mp hr)) ht
  have hu := mirror_rank B (Nat.le_of_lt_succ (mem_range.mp hr)) ht
  omega

theorem mirror_pot (ht : t ≤ k+h) :
    pot (k+h) (spectrum A) t + pot (k+h) (spectrum B) (k+h-t) =
    pot (k+h) (spectrum B) t + pot (k+h) (spectrum A) (k+h-t) := by
  have h1 := (spectral_identity A t).trans (spectral_identity B t).symm
  have h2 := (spectral_identity A (k+h-t)).trans (spectral_identity B (k+h-t)).symm
  have h3 := mirror_cost A B ht
  omega

theorem short_hinge (hab : Above (k+h) (spectrum A) (spectrum B))
    (hne : ¬ ∀ d ≤ k+h, spectrum A d = spectrum B d) :
    ∃ t, 2*t ≤ k+h ∧ pot (k+h) (spectrum B) t < pot (k+h) (spectrum A) t := by
  by_contra! hn
  apply hne
  apply pot_injective
  intro t
  by_cases ht : k+h ≤ t
  · exact (hab.2 _ ht).symm
  by_cases hx : 2*t ≤ k+h
  · exact le_antisymm (hn _ hx) (hab.1 _)
  have hm := mirror_pot A B (show t ≤ k+h by omega)
  have := hn (k+h-t) (by omega)
  have := hab.1 (k+h-t)
  omega

end Cylinder
