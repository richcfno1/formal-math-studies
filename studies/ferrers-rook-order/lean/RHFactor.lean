import RHChart

/-! # Two cyclic moves and the product formula -/

namespace Rook
open Finset Equiv
noncomputable section
variable {n : ℕ} (b : Board (n+1))

def lower : Board (n+1) := fun i => b i - 1
def cycle : Board (n+1) := Fin.cons 0 (fun i : Fin n => b i.castSucc)

theorem rotated_row (hb : Ferrers b) (h : 0 < b 0) (σ : Assignment (n+1)) :
    hits b σ = hits (lower b) (finRotate (n+1) * σ) + 1 := by
  have he (i : Fin (n+1)) : cell b σ i =
      cell (lower b) (finRotate (n+1) * σ) i + if σ i = Fin.last n then 1 else 0 := by
    have h1 := h.trans_le (hb.1 (Fin.zero_le i))
    have h2 := hb.2 i
    rw [cell, cell, Perm.mul_apply, coe_finRotate, lower]
    by_cases ht : σ i = Fin.last n
    · rw [ht, Fin.val_last]
      simp only [ite_true]
      split <;> split <;> omega
    simp only [ite_eq_right ht, add_zero]
    split <;> split <;> omega
  have hu : (∑ i, if σ i = Fin.last n then 1 else 0) = 1 := by
    rw [Equiv.sum_comp σ (fun x => if x = Fin.last n then (1 : ℕ) else 0)]
    simp
  simp only [hits, he, sum_add_distrib, hu]

theorem rot_cast (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := by
  apply Fin.ext
  rw [coe_finRotate, ite_eq_right (Fin.castSucc_ne_last _), Fin.val_castSucc, Fin.val_succ]

theorem rotated_col (h : b (Fin.last n) = n+1) (σ : Assignment (n+1)) :
    hits b σ = hits (cycle b) (σ * (finRotate (n+1))⁻¹) + 1 := by
  let τ := σ * (finRotate (n+1))⁻¹
  have hz : cell (cycle b) τ 0 = 0 := by
    simp [cell,cycle,(τ 0).isLt.not_ge]
  have ht (i : Fin n) : τ i.succ = σ i.castSucc := by
    rw [← rot_cast]
    exact congrArg σ ((finRotate (n+1)).symm_apply_apply i.castSucc)
  have he (i : Fin n) : cell (cycle b) τ i.succ = cell b σ i.castSucc := by
    simp [cell,cycle,ht]
  have hl : cell b σ (Fin.last n) = 1 := by simp [cell,h]
  change hits b σ = hits (cycle b) τ + 1
  rw [hits, hits, Fin.sum_univ_castSucc, Fin.sum_univ_succ, hz, zero_add, hl]
  simp only [he]

theorem cycle_eval (h : b (Fin.last n) = n+1) (t : ℕ) :
    eval (roots b) t = eval (roots (cycle b)) (t+1) := by
  rw [eval_roots, eval_roots, Fin.prod_univ_castSucc, Fin.prod_univ_succ, h,
    Fin.val_last, mul_comm]
  congr 1
  · simp [cycle]
    ring
  refine prod_congr rfl fun i _ => ?_
  simp [cycle]
  ring

theorem lower_eval (hb : Ferrers b) (h : 0 < b 0) (t : ℕ) :
    eval (roots b) t = eval (roots (lower b)) (t+1) := by
  rw [eval_roots,eval_roots]
  refine prod_congr rfl fun i _ => ?_
  have h1 := h.trans_le (hb.1 (Fin.zero_le i))
  rw [lower, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  ring

theorem cycle_ferrers (hb : Ferrers b) : Ferrers (cycle b) := by
  constructor
  · intro i j hij
    cases i using Fin.cases with
    | zero => simp [cycle]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        simp only [cycle, Fin.cons_succ]
        exact hb.1 (by simpa using hij)
  · intro i
    cases i using Fin.cases
    · simp [cycle]
    · simp only [cycle, Fin.cons_succ]
      exact hb.2 _

theorem cycle_area (h : b (Fin.last n) = n+1) : area (cycle b) < area b := by
  rw [area, area, Fin.sum_univ_succ, Fin.sum_univ_castSucc b, h]
  simp [cycle]

theorem lower_area (h : 0 < b 0) : area (lower b) < area b := by
  exact sum_lt_sum (fun _ _ => Nat.sub_le _ _) ⟨0,mem_univ _,by unfold lower; omega⟩

theorem smaller_eval (h0 : b 0 = 0) (t : ℕ) :
    eval (roots b) (t+1) = ((t:ℝ)+1) * eval (roots (dropFirst b)) t := by
  rw [eval_roots, eval_roots, Fin.prod_univ_succ, h0]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, sub_zero, Nat.cast_add, Nat.cast_one]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one,dropFirst]
  ring

theorem rotated_test {c : Board (n+1)} {e : Assignment (n+1) ≃ Assignment (n+1)}
    (he : ∀ σ, hits b σ = hits c (e σ) + 1) (t : ℕ) :
    score b (test (n+1) t) = score c (test (n+1) (t+1)) := by
  apply Fintype.sum_equiv e
  intro σ
  rw [he, test, test, show t+(hits c (e σ)+1)=t+1+hits c (e σ) by omega]

theorem hit_transform {m : ℕ} (B : Board m) (hb : Ferrers B) (t : ℕ) :
    score B (test m t) = eval (roots B) t := by
  induction m generalizing t with
  | zero => simp [score,test,eval_roots]
  | succ n ih =>
    induction B using WellFounded.induction (measure area).wf generalizing t with
    | h B recB =>
      by_cases hp : 0 < B 0
      · have hf : Ferrers (lower B) := ⟨fun _ _ h => Nat.sub_le_sub_right (hb.1 h) _,
          fun i => (Nat.sub_le _ _).trans (hb.2 i)⟩
        rw [rotated_test B (c := lower B) (e := Equiv.mulLeft (finRotate (n+1)))
          (rotated_row B hb hp), lower_eval B hb hp, recB _ (lower_area B hp) hf]
      by_cases ht : B (Fin.last n) = n+1
      · rw [rotated_test B (c := cycle B) (e := Equiv.mulRight (finRotate (n+1))⁻¹)
          (rotated_col B ht), cycle_eval B ht, recB _ (cycle_area B ht) (cycle_ferrers B hb)]
      have h0 : B 0 = 0 := by omega
      have hs (i : Fin (n+1)) : B i ≤ n := by
        have := hb.2 (Fin.last n)
        have := hb.1 (Fin.le_last i)
        omega
      have hf : Ferrers (dropFirst B) := ⟨fun _ _ h => hb.1 (Fin.succ_le_succ_iff.mpr h),
        fun _ => hs _⟩
      cases t with
      | zero => rw [vacant B h0, eval_roots, Fin.prod_univ_succ, h0]; simp
      | succ t => rw [remove_square B hs h0, smaller_eval B h0, ih _ hf]

end
end Rook
