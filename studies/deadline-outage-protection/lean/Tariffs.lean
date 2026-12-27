import Protect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Nonincreasing costs and cumulative monotonicity in the outage budget. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

variable {D Z : Finset ℕ} {c : ℕ → ℕ}

theorem count_prices (cap : ℕ) (bound : ∀ k ∈ H, c k ≤ cap) :
    ∑ k ∈ H, c k = ∑ a ∈ range cap, (H.filter (fun k => a < c k)).card := by
  have e : ∀ k ∈ H, c k = ∑ a ∈ range cap, if a < c k then 1 else 0 := by
    intro k hk
    have eq : (range cap).filter (fun a => a < c k) = range (c k) := by
      ext a
      simp only [mem_filter,mem_range]
      have := bound k hk
      omega
    simp [eq]
  rw [sum_congr rfl e, sum_comm]
  exact sum_congr rfl fun a _ => by simp

theorem tariff (mono : Antitone c) (past : ∀ t, (pastSet H t).card ≤ (pastSet Z t).card) :
    ∑ k ∈ H, c k ≤ ∑ k ∈ Z, c k := by
  rw [count_prices (c 0) (fun k _ => mono (Nat.zero_le k)),
    count_prices (H := Z) (c 0) (fun k _ => mono (Nat.zero_le k))]
  refine sum_le_sum fun a _ => ?_
  let S := (H ∪ Z).filter fun k => a < c k
  by_cases h : S.Nonempty
  · let t := S.max' h
    have ht : a < c t := (mem_filter.mp (max'_mem S h)).2
    have eq : ∀ U ⊆ H ∪ Z, (U.filter fun k => a < c k) = pastSet U (t+1) := by
      intro U sub
      ext k
      simp only [mem_filter,pastSet,Nat.lt_succ_iff]
      exact ⟨fun ⟨hk,lt⟩ => ⟨hk, le_max' S k (mem_filter.mpr ⟨sub hk,lt⟩)⟩,
        fun ⟨hk,le⟩ => ⟨hk, ht.trans_le (mono le)⟩⟩
    rw [eq H subset_union_left,eq Z subset_union_right]
    exact past _
  have z : (H.filter (fun k => a < c k)) = ∅ :=
    eq_empty_of_forall_notMem fun k e => h ⟨k,filter_subset_filter _ subset_union_left e⟩
  simp [z]

theorem cheapest (hw : Windows W) (h : Robust W D b) (mono : Antitone c)
    {n : ℕ} (bound : ∀ k ∈ D, k < n) (sub : Z ⊆ D) (hz : Robust W Z b) :
    ∑ k ∈ prune W D b n, c k ≤ ∑ k ∈ Z, c k :=
  tariff mono ((prefix_minimum hw h bound).2 Z sub hz)

theorem stronger {d : ℕ} (hw : Windows W) (h : Robust W D d) (le : b ≤ d)
    {n : ℕ} (bound : ∀ k ∈ D, k < n) (t : ℕ) :
    (pastSet (prune W D b n) t).card ≤ (pastSet (prune W D d n) t).card := by
  have small : ∀ H, Robust W H d → Robust W H b := fun _ e E f g => e E f (g.trans le)
  obtain ⟨hz,sub,_⟩ := prune_spec h n
  exact (prefix_minimum hw (small D h) bound).2 _ sub (small _ hz) t

end Outage
