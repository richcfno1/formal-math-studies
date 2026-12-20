import Projected
import Separate
import Action
import Majority

/-! # The entropy bound for point-transitive, separating families -/

namespace Capped
open Finset Capped.Symmetric

theorem Symmetric.estimates {J : Type} [Fintype J] [DecidableEq J]
    (s : ℕ) (h : Fintype.card J = 2*s) (hs : 2 ≤ s) :
    let F := reduced J s (reps s)
    1 < F.card ∧ (∀ i, frequency F i ≤ ((s : ℝ)+2)/(2*s)) ∧
      (1-5/(↑(2*s : ℕ) : ℝ)) * Real.log F.card ≤ unionEntropy F := by
  let F := reduced J s (reps s)
  let P := fun j : J => (primary s j).image (project s (reps s))
  have hd := proj_disjoint s h hs
  have hlo : 2*s * 2^width s ≤ F.card := by
    have hp : (↑(univ : Finset J) : Set J).PairwiseDisjoint P :=
      fun j _ l _ hj => hd j l hj
    have hx : univ.biUnion P ⊆ F := biUnion_subset.mpr fun j _ => proj_sub s j
    simpa only [card_biUnion hp,P,proj_card s h,sum_const,card_univ,h,smul_eq_mul] using
      card_le_card hx
  have hhi : F.card ≤ (2*s+1) * 2^width s :=
    card_image_le.trans (size_upper s h hs)
  have hp : 1 < F.card := lt_of_lt_of_le (lt_of_lt_of_le (by omega : 1 < 2*s)
    (Nat.le_mul_of_pos_right _ (by positivity))) hlo
  refine ⟨hp,?_,?_⟩
  · intro i
    have hm : (0 : ℝ) < F.card := Nat.cast_pos.mpr (by omega)
    have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    change (deg F i : ℝ) / F.card ≤ _
    rw [div_le_div_iff₀ hm (by positivity)]
    have H : deg F i * (2*s) ≤ (s+2)*F.card := by
      calc
        _ ≤ ((s+2)*2^width s) * (2*s) := Nat.mul_le_mul_right _ (proj_degree s h hs i)
        _ = (s+2)*(2*s*2^width s) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hlo
    exact_mod_cast H
  · apply rate (by omega : 4 ≤ 2*s) (width_lower s) (retained_ratio s hs) hhi hp
    simpa only [h] using entropy_lower F P (2^width s) (2^retained s)
      (by positivity) (by positivity) (proj_sub s) (proj_card s h) hd (proj_fibers s h hs)

theorem transitive_counterexample {u v : ℝ} (hu : 1/2 < u) (hv : v < 1) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (F : Family I),
      1 < F.card ∧ Closed F ∧ Transitive F ∧ Separates F ∧
      (∀ i j, frequency F i = frequency F j) ∧
      (∀ i, 1/2 < frequency F i ∧ frequency F i < u) ∧
      v * Real.log F.card < unionEntropy F := by
  obtain ⟨s,hs,ha,hb⟩ := choose_size hu hv
  let J := Fin (2*s)
  have h : Fintype.card J = 2*s := Fintype.card_fin _
  obtain ⟨hm,hp,hl⟩ := Symmetric.estimates s h hs
  have ht := Symmetric.transitive J s (reps s)
  exact ⟨_,_,_,reduced J s (reps s),hm,reduced_closed _ _,ht,separates s h hs,
    ht.equal,fun i => ⟨majority s h hs i,(hp i).trans_lt ha⟩,
    (mul_lt_mul_of_pos_right hb (Real.log_pos (by exact_mod_cast hm))).trans_le hl⟩

end Capped
