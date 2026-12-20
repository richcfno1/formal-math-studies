import Words

namespace Kotzig
open Finset
noncomputable section
open scoped Classical

variable {n m a b k d : ℕ} {w v : List Bool}

def mark (c : Bool) (t k : ℕ) : Prop :=
  if c then 1 + t%2 ≤ k%5 ∧ k%5 ≤ 2 + t%2
       else t%2 ≤ k%5 ∧ k%5 ≤ 2 + t%2

def pureMark (t k : ℕ) : Prop :=
  if t%2 = 0 then 1 ≤ k%5 ∧ k%5 ≤ 3 else k%5 = 2

theorem fence_rule {c : Bool} {t k : ℕ} {w : List Bool} (h : Fence w c t) :
    P (w ++ ones k) ↔ mark c t k := by
  obtain ⟨⟨B,a⟩,e⟩ := h
  match k with
  | 0 =>
    rw [show w ++ ones 0 = w by simp [ones]]
    cases c
    · rw [zero_base ⟨_,a⟩ e]
      simp [mark]
    · simp [last_pair a e.last, mark]
  | 1 =>
    rw [one_rule w a e.last]
    cases c
    · simp [mark]; omega
    · have f : Ending (true :: false :: B) t := a ▸ e
      rw [fence_rule f.zero_shift]
      simp [mark]
      omega
  | k+2 =>
    rw [two_rule w a k, fence_rule (e.prefix true)]
    cases c
    · simp [mark]
      omega
    · have f : Ending (true :: false :: B) t := a ▸ e
      rw [fence_rule f.zero_shift]
      simp [mark]
      omega
termination_by k

theorem pure_rule {t k : ℕ} : P (tail (t+1) ++ ones k) ↔ pureMark t k := by
  have h : Fence (false :: false :: false :: tail t) false t := by
    exact ⟨⟨_,rfl⟩,[false],rfl⟩
  match k with
  | 0 =>
    rw [show tail (t+1) ++ ones 0 = tail (t+1) by simp [ones]]
    simp [last_pair (tail_start t) (tail_end t), pureMark]
  | 1 =>
    rw [one_rule _ (tail_start t) (tail_end t), fence_rule h]
    simp [mark,pureMark]
  | k+2 =>
    rw [two_rule _ (tail_start t) k, fence_rule h, ← tail_start (t+1), pure_rule (t := t+1)]
    simp [mark,pureMark]
    split_ifs <;> omega
termination_by k

theorem forward_rule (k : ℕ) :
    P (ones (k+1) ++ [false]) ↔ k%2 = 1 ∧ 3 ≤ k%5 := by
  have a : ones (k+1) ++ [false] = true :: (ones k ++ [false]) := by rw [ones_start];rfl
  have z : ones (k+1) ++ [false] = ones k ++ [true,false] := by rw [ones_end];simp
  have f : Fence [false,false] false 0 := ⟨⟨_,rfl⟩,[],rfl⟩
  have h : P (false :: false :: ones k) ↔ mark false 0 k := fence_rule f
  have l : P (ones k ++ [false] ++ [false]) ↔ k%2 = 0 := by
    rw [List.append_assoc]
    exact locks k 0
  rw [p_rules a z,h,l]
  simp [mark]
  omega

def residue (n : ℕ) := n%10 = 3 ∨ n%10 = 7 ∨ n%10 = 8

theorem ring_rule (k : ℕ) : P (ones (k+2)) ↔ residue (k+3) := by
  have a : ones (k+2) = true :: ones (k+1) := ones_start _
  have z : ones (k+2) = ones k ++ [true,true] := List.replicate_add k 2 true
  have h : P (true :: false :: ones k) ↔ pureMark 0 k := pure_rule (t := 0) (k := k)
  rw [p_rules a z,h,forward_rule]
  simp [pureMark,residue]
  omega

end
end Kotzig
