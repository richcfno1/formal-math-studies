import Rigidity

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Zagreb
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable [DecidableEq V] [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

/-- Canonical tree with m−1 two-edge arms and r+1 direct leaves. -/
def spider (m r : ℕ) : SimpleGraph (nodes (m-1) r) := model (m-1) r

theorem all_orders {m r : ℕ} (hm : 4 ≤ m) :
    Fintype.card (nodes (m-1) r) = 2*m+r ∧
    (spider m r).IsTree ∧ matchingNumber (spider m r) m ∧
    figure (spider m r) m r ∧ ZC2 (spider m r) = bound m r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have h := model_tree k r
  have mat := model_match k r
  have n := size_nodes k r
  have hc := central_degree k r
  exact ⟨n,h,mat,figure_of_centre hm n h mat.1 hc,max_of_centre hm n h mat.1 hc⟩

theorem classification {m r : ℕ} (hm : 4 ≤ m) (hr : r = 1 ∨ r = 2)
    (hn : Fintype.card V = 2 * m + r) (h : G.IsTree) (mat : hasMatching G m) :
    ZC2 G ≤ bound m r ∧ (ZC2 G = bound m r ↔ Nonempty (spider m r ≃g G)) := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  refine ⟨(two_orders hm hr hn h mat).1, fun tight => ?_, fun ⟨e⟩ => ?_⟩
  · obtain ⟨c,hc⟩ := centre_of_max hm hr hn h mat tight
    exact rigid hm hn h mat hc
  · apply max_of_centre hm hn h mat
    exact (e.degree_eq (.inl none)).trans (central_degree k r)

/-- Wang–Zhong–Ding, Conjecture 3.1(1). -/
theorem first {m : ℕ} (hm : 4 ≤ m) (hn : Fintype.card V = 2 * m + 1)
    (h : G.IsTree) (mat : matchingNumber G m) :
    ZC2 G ≤ m * (m - 1) * (m + 2) ∧
      (ZC2 G = m * (m - 1) * (m + 2) ↔ Nonempty (spider m 1 ≃g G)) := by
  have eq : bound m 1 = m * (m - 1) * (m + 2) := by
    unfold bound
    rw [Nat.add_sub_cancel,mul_comm (m - 1) m]
  rw [← eq]
  exact classification hm (Or.inl rfl) hn h mat.1

/-- Wang–Zhong–Ding, Conjecture 3.1(2). -/
theorem second {m : ℕ} (hm : 4 ≤ m) (hn : Fintype.card V = 2 * m + 2)
    (h : G.IsTree) (mat : matchingNumber G m) :
    ZC2 G ≤ (m - 1) * (m + 1) * (m + 3) ∧
      (ZC2 G = (m - 1) * (m + 1) * (m + 3) ↔ Nonempty (spider m 2 ≃g G)) := by
  have eq : bound m 2 = (m - 1) * (m + 1) * (m + 3) := by
    unfold bound
    rw [show m + 2 - 1 = m + 1 by omega]
  rw [← eq]
  exact classification hm (Or.inr rfl) hn h mat.1

end Zagreb
