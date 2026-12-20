import Compression

/-! # A length bound for schedules with two inputs -/

namespace Orient
open Finset

variable {I J : Type}

/-- Count instructions that expand the input at position j. -/
def expansions (s : Schedule I J) (j : J) : ℕ :=
  s.countP (fun t => !t.2 j)

/-- Each valid instruction designates at least one position for shifting,
so at most one of the two positions can expand. -/
theorem expansions_add_le (s : Schedule I Bool) (h : valid s) :
    expansions s false + expansions s true ≤ s.length := by
  induction s with
  | nil => simp [expansions]
  | cons t s ih =>
    have ht := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    obtain ⟨j,hj⟩ := h t List.mem_cons_self
    unfold expansions at ht ⊢
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    cases j <;> simp [hj] <;> split <;> omega

variable [DecidableEq I]

theorem expand_card_le (i : I) (F : Family I) : (expand i F).card ≤ F.card * 2 := by
  rw [expand,Nat.mul_two]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem run_card_le (F : J → Family I) (s : Schedule I J) (j : J) :
    (run F s j).card ≤ (F j).card * 2 ^ expansions s j := by
  induction s generalizing F with
  | nil => simp [run,expansions]
  | cons t s ih =>
    refine (ih (step t.1 t.2 F)).trans ?_
    cases h : t.2 j
    · simp only [step,h,Bool.false_eq_true,ite_false,expansions,List.countP_cons,
        Bool.not_false,ite_true,Nat.pow_succ]
      rw [Nat.mul_comm _ 2,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (expand_card_le _ _)
    · simp [step,h,shift_card,expansions]

variable [Fintype I]

/-- Common rows lie in each output. At least one of the two outputs has
expanded no more than half as many times as the length of the schedule. -/
theorem common_capacity (F : Bool → Family I) (s : Schedule I Bool) (h : valid s) :
    (common (run F s)).card ≤ max (F false).card (F true).card * 2^(s.length / 2) := by
  have ht := expansions_add_le s h
  obtain ⟨j,hj⟩ : ∃ j, expansions s j ≤ s.length / 2 := by
    by_cases h₀ : expansions s false ≤ s.length / 2
    · exact ⟨false,h₀⟩
    · exact ⟨true,by omega⟩
  have hsub : common (run F s) ⊆ run F s j := fun _ hx => (mem_common _ _).mp hx j
  refine (card_le_card hsub).trans ((run_card_le F s j).trans ?_)
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by decide) hj)
  cases j
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

end Orient
