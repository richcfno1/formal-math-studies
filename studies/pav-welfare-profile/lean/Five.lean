import Global

/-! A twelve-voter example makes the uniform six-seat threshold sharp.
Only finite natural-number counts are evaluated by kernel reduction. -/

namespace Approval.Five
open Finset
noncomputable section

def left : Finset (Fin 10) := {0,1,2,3,4}
def right : Finset (Fin 10) := {5,6,7,8,9}
def better : Finset (Fin 10) := {2,3,4,5,6}
def poll (v : Fin 12) : Finset (Fin 10) :=
  match v.val with
  | 0 => {0,5,7,8,9}
  | 1 => {0,6}
  | 2 => {0,5,6,7,8,9}
  | 3 => {1,5,7,8,9}
  | 4 => {1,6}
  | 5 => {1,5,6,7,8,9}
  | 6 | 7 => {2}
  | 8 | 9 => {3}
  | _ => {4}

def twice (T : Finset (Fin 10)) : ℕ :=
  ∑ v, (if count T (poll v) = 0 then 0 else if count T (poll v) = 1 then 2 else 3)

theorem scaled (T : Finset (Fin 10)) (h : ∀ v, count T (poll v) ≤ 2) :
    (twice T : ℝ) = 2 * score harm poll T := by
  rw [twice, Nat.cast_sum, score, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have hv := h v
  generalize count T (poll v) = n at *
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    norm_num [points, sum_range_succ, harm]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem checks :
    (∀ v, count left (poll v) ≤ 2) ∧ twice left = 24 ∧
    (∀ v, count better (poll v) ≤ 2) ∧ twice better = 26 ∧
    (∀ i ∈ left, ∀ j ∉ left, (∀ v, count (replace left i j) (poll v) ≤ 2) ∧
      twice (replace left i j) = 24) ∧
    (∀ i, (fans poll i).card ≤ 4) ∧
    (∑ v, count left (poll v)) = 12 ∧ (∑ v, count right (poll v)) = 20 := by
  decide +kernel

theorem counterexample :
    Extremal poll left right 0 5 ∧ Efficient poll right ∧
      (∀ i, i ∈ left ∪ right) ∧ ¬ Winner harm poll left := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := checks
  have hl := scaled left h1
  rw [h2, Nat.cast_ofNat] at hl
  have hw : Stable harm poll left := by
    intro i hi j hj
    obtain ⟨hc,he⟩ := h5 i hi j hj
    have hx := scaled _ hc
    rw [he, Nat.cast_ofNat] at hx
    linarith
  have ha : welfare poll left = 12 := by
    rw [welfare, ← Nat.cast_sum, h7, Nat.cast_ofNat]
  have hb : welfare poll right = 20 := by
    rw [welfare, ← Nat.cast_sum, h8, Nat.cast_ofNat]
  have he : piece harm 0 5 1 = profile harm 0 5 :=
    (unrestricted_contact (by decide) (by decide)).mpr (by decide)
  refine ⟨⟨by unfold Shape; decide, by decide, by decide, hw, by rw [hb]; norm_num, ?_⟩,
    ?_, by decide, ?_⟩
  · rw [ha,hb, ← he, harmonic_piece (by decide)]
    norm_num [top,base]
  · intro T ht
    rw [hb, welfare_columns]
    refine (sum_le_sum (s := T) (g := fun _ => (4 : ℝ)) (fun i _ => ?_)).trans_eq ?_
    · exact_mod_cast h6 i
    rw [sum_const, nsmul_eq_mul, ht, show right.card = 5 by decide]
    norm_num
  · intro h
    have hx := scaled better h3
    rw [h4, Nat.cast_ofNat] at hx
    linarith [h better (by decide)]

end
end Approval.Five
