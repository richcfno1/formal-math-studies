import PathBound
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! A shortest path to the next omitted vertex has available interior. -/

open Finset
open scoped Classical
noncomputable section
namespace Shearer
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : V → ℝ} {S T : Finset V}

open SimpleGraph

theorem route_support {u v : V} (w : G.Walk u v) (hw : w.IsPath) (hne : u ≠ v)
    (h : ∀ i ∈ w.support, i ≠ u → i ≠ v → i ∈ S) : Route G S u v w.length := by
  induction w generalizing S with
  | nil => exact (hne rfl).elim
  | @cons u a v e w ih =>
    have hn := hw.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hn
    by_cases he : a = v
    · subst a
      have hnil : w.length = 0 := by
        cases w with
        | nil => rfl
        | cons e w =>
          simp [Walk.support_cons, w.end_mem_support] at hn
      rw [Walk.length_cons, hnil]
      exact .edge e
    · have ha : a ∈ S := h a (by simp [w.start_mem_support]) e.ne.symm he
      refine .step ha e (ih ((Walk.isPath_def _).mpr hn.2) he ?_)
      intro i hi hia hiv
      exact mem_erase.mpr ⟨hia, h i (by simp [hi]) (fun h' => hn.1 (h' ▸ hi)) hiv⟩

omit [DecidableEq V] in
theorem prefix_strict {u v i : V} {w : G.Walk u v} (hi : i ∈ w.support) (hne : i ≠ v) :
    G.dist u i < w.length := by
  obtain ⟨a,b,rfl⟩ := Walk.mem_support_iff_exists_append.mp hi
  rw [Walk.length_append]
  refine lt_of_le_of_lt (SimpleGraph.dist_le a) (Nat.lt_add_of_pos_right ?_)
  cases b with
  | nil => exact (hne rfl).elim
  | cons => simp

variable [Fintype V]

theorem nearest_route (hc : G.Connected) {K : Finset V} (hk : 1 < K.card) :
    ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧ Route G (univ \ K) u v (G.dist u v) := by
  obtain ⟨u,hu,x,hx,hux⟩ := one_lt_card.mp hk
  obtain ⟨v,hv,hmin⟩ := (K.erase u).exists_min_image (G.dist u)
    ⟨x, mem_erase.mpr ⟨hux.symm,hx⟩⟩
  obtain ⟨hne,hvk⟩ := mem_erase.mp hv
  obtain ⟨w,hw⟩ := (hc u v).exists_walk_length_eq_dist
  refine ⟨u,hu,v,hvk,hne.symm,?_⟩
  rw [← hw]
  apply route_support w (w.isPath_of_length_eq_dist hw) hne.symm
  intro i hi hn hv'
  refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
  exact (prefix_strict hi hv').not_ge (hw.le.trans (hmin i (mem_erase.mpr ⟨hn,h⟩)))

end Shearer
