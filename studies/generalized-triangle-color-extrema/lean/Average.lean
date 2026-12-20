import Rigidity

/-! Average over all unordered pairs of colors by summing both orders. -/
namespace ColoredF5
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C]
variable {S : Finset V} {I : Finset C} {H : Family V C} {i j : C}

def countOff (I : Finset C) (g : C → C → ℕ) :=
  ∑ i ∈ I, ∑ j ∈ I, if i = j then 0 else g i j

theorem off_left (I : Finset C) (g : C → ℕ) :
    countOff I (fun i _ => g i) = (I.card-1) * ∑ i ∈ I, g i := by
  rw [countOff,mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [← sum_erase_add _ _ hi,ite_eq_left rfl,add_zero]
  rw [sum_eq_card_nsmul (b := g i) (fun j hj => ite_eq_right (mem_erase.mp hj).1.symm),
    nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hi]

theorem off_right (I : Finset C) (g : C → ℕ) :
    countOff I (fun _ j => g j) = (I.card-1) * ∑ i ∈ I, g i := by
  rw [← off_left I g,countOff,countOff,sum_comm]
  refine sum_congr rfl ?_
  intro j _
  refine sum_congr rfl ?_
  intro i _
  by_cases h : j = i
  · subst i; rfl
  · simp [h,Ne.symm h]

theorem off_const (I : Finset C) (b : ℕ) :
    countOff I (fun _ _ => b) = (I.card-1) * (I.card*b) := by
  rw [off_left I (fun _ => b),sum_const,nsmul_eq_mul,Nat.cast_id]

omit [DecidableEq V] in
theorem off_pair (I : Finset C) (H : Family V C) :
    countOff I (fun i j => #(H i) + #(H j)) = (I.card-1) * (2 * total I H) := by
  rw [two_mul,mul_add,total]
  conv_rhs => lhs; rw [← off_left]
  rw [← off_right,countOff,countOff,countOff,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  split <;> simp

omit [DecidableEq V] in
theorem average {b : ℕ} (p : 2 ≤ I.card)
    (a : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(H i) + #(H j) ≤ b) :
    2 * total I H ≤ I.card * b ∧ (2 * total I H = I.card * b →
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(H i) + #(H j) = b) := by
  have q : ∀ i ∈ I, ∀ j ∈ I, (if i = j then 0 else #(H i) + #(H j)) ≤
      if i = j then 0 else b := by
    intro i hi j hj
    split
    · exact le_rfl
    · exact a i hi j hj ‹i ≠ j›
  have r := fun i hi => sum_le_sum (q i hi)
  have l : countOff I (fun i j => #(H i) + #(H j)) ≤ countOff I (fun _ _ => b) :=
    sum_le_sum r
  rw [off_pair,off_const] at l
  refine ⟨Nat.le_of_mul_le_mul_left l (by omega),?_⟩
  intro e i hi j hj d
  have sat : countOff I (fun i j => #(H i) + #(H j)) = countOff I (fun _ _ => b) := by
    rw [off_pair,off_const,e]
  have s := (sum_eq_sum_iff_of_le r).mp sat i hi
  simpa [d] using (sum_eq_sum_iff_of_le (q i hi)).mp s j hj

omit [DecidableEq V] in
theorem same_size {b : ℕ} (p : 3 ≤ I.card)
    (a : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(H i) + #(H j) = b) (hi : i ∈ I) :
    2 * #(H i) = b := by
  obtain ⟨j,hj,d⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i} : Finset C) < I.card by simpa using (show 1 < I.card by omega))
  obtain ⟨k,hk,q⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,j} : Finset C) < I.card by
      have : i ≠ j := fun u => d (by simp [u])
      rw [card_insert_of_notMem (by simp [this]),card_singleton]
      omega)
  simp at d q
  have := a i hi j hj (Ne.symm d)
  have := a i hi k hk (Ne.symm q.1)
  have := a j hj k hk (Ne.symm q.2)
  omega

/-- Three or more colors give strict inequality in the pair average at order ≥ 7. -/
theorem Valid.strict (h : Valid S I H) (n : 7 ≤ S.card) (p : 3 ≤ I.card) :
    2 * total I H < I.card * S.card.choose 3 := by
  have a : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(H i) + #(H j) ≤ S.card.choose 3 := by
    intro i hi j hj d
    rw [← h.pair_mass hi hj]
    exact ((h.good hi hj d).large n).1
  have u := average (by omega : 2 ≤ I.card) a
  apply lt_of_le_of_ne u.1
  intro e
  obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp (by omega : 1 < I.card)
  have r := u.2 e
  have si := same_size p r hi
  have sj := same_size p r hj
  have x := Nat.choose_pos (show 3 ≤ S.card by omega)
  have q := ((h.good hi hj d).large n).2 ((h.pair_mass hi hj).trans (r i hi j hj d))
  rcases h.one_color (by omega) hi hj d q with t|t
  · rw [t.2,card_empty] at sj; omega
  · rw [t.2,card_empty] at si; omega

end ColoredF5
