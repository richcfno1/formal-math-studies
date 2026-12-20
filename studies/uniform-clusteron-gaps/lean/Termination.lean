import Rooms

open Finset
namespace Clusteron
noncomputable section

/-- Read the heights left-to-right, using the complement as the digit.
A first increased height dominates the possible unit changes later. -/
def score (n : ℕ) (h : State) : ℕ → ℕ
  | 0 => 0
  | i+1 => 2 * score n h i + ((n:ℤ) - h i).toNat

theorem score_agree {n : ℕ} {h f : State} (a : ℕ)
    (ha : ∀ i, i < a → h i = f i) :
    score n h a = score n f a := by
  induction a with
  | zero => rfl
  | succ i ih =>
    rw [score,score,ha i (by omega),ih (fun j hj => ha j (by omega))]

theorem score_drop {n : ℕ} {h f : State} (a : ℕ) (ha : a < n)
    (old : ∀ i, i < a → h i = f i)
    (rise : h a < f a) (bound : h a < n)
    (loss : ∀ i, h i - 1 ≤ f i) :
    score n f n < score n h n := by
  have H (i : ℕ) (hi : a < i) : score n f i < score n h i := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [score,score]
      by_cases e : i = a
      · subst i
        rw [score_agree _ old]
        omega
      have := ih (by omega)
      have := loss i
      omega
  exact H _ ha

theorem termination {n k : ℕ} {h : State} (v : Valid n h) (c : k ∈ choices n h) :
    score n (move h k) n < score n h n := by
  have hk : k < n := by have := (choice_iff.mp c).1;omega
  have hm : (block n h (key h k)).Nonempty :=
    ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,rfl⟩⟩
  obtain ⟨a,b,hab,hb,H⟩ := block_bounds v hm
  have ha : a < n := by omega
  apply score_drop a ha _ _ (v.bounds _ ha).2 (fun i => (delta_bound h i k).1)
  · intro i hi
    rw [move_block H rfl i (by omega)]
    simp [show ¬ a ≤ i by omega]
  · have h' := ((H k hk).mp rfl).1
    rw [move_block H rfl a ha]
    simp [hab,h']

end
end Clusteron
