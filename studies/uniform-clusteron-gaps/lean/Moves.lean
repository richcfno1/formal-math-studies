import Board

open Finset
namespace Clusteron
noncomputable section

theorem delta_bound (h : State) (i k : ℕ) :
    h i - 1 ≤ move h k i ∧ move h k i ≤ h i+1 := by
  unfold move
  split_ifs <;> omega

theorem move_bounds {n k : ℕ} {h : State} (v : Valid n h) (c : k ∈ choices n h)
    (i : ℕ) (hi : i < n) : 0 ≤ move h k i ∧ move h k i < n := by
  obtain ⟨hk,he⟩ := choice_iff.mp c
  have h0 := v.bounds k (by omega)
  have h1 := v.bounds (k+1) hk
  have h2 := v.bounds i hi
  unfold key at he
  unfold move key
  split_ifs <;> omega

theorem move_ordered {n k : ℕ} {h : State} (v : Valid n h)
    (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
    key (move h k) j ≤ key (move h k) i := by
  have H := v.ordered i j hij hj
  unfold key at H
  unfold key move
  unfold key
  split_ifs <;> omega

theorem move_drop {n k : ℕ} {h : State} (v : Valid n h) (c : k ∈ choices n h)
    (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
    move h k i ≤ move h k j + 1 := by
  obtain ⟨hk,he⟩ := choice_iff.mp c
  have old := v.drop i j hij hj
  have l : i ≤ k → h i ≤ h k + 1 := fun h => v.drop i k h (by omega)
  have r : k < j → h (k+1) ≤ h j + 1 := fun h => v.drop _ _ h hj
  have f : k ≤ i → key h i ≤ key h k := fun h => v.ordered k i h (by omega)
  have g : j ≤ k → key h k ≤ key h j := fun h => v.ordered j k h (by omega)
  have ord := v.ordered i j hij hj
  unfold key at he f g ord
  unfold move key
  split_ifs <;> omega

theorem valid_move {n k : ℕ} {h : State} (v : Valid n h) (c : k ∈ choices n h) :
    Valid n (move h k) := by
  refine ⟨move_bounds v c,move_ordered v,move_drop v c,?_⟩
  obtain ⟨hk,he⟩ := choice_iff.mp c
  have hne : move h k k ≠ move h k (k+1) := by
    simp [move,he]
    unfold key at he
    omega
  by_cases heq : move h k k = move h k 0
  · exact ⟨k+1,hk,fun h => hne (heq.trans h.symm)⟩
  · exact ⟨k,by omega,heq⟩

theorem move_block {n a b k : ℕ} {h : State} {g : ℤ}
    (H : ∀ i, i < n → (key h i = g ↔ a ≤ i ∧ i ≤ b))
    (hk : key h k = g) (i : ℕ) (hi : i < n) :
    move h k i =
      if a ≤ i ∧ i ≤ b then (if i ≤ k then h i + 1 else h i - 1) else h i := by
  simp only [move,hk,H _ hi]

end
end Clusteron
