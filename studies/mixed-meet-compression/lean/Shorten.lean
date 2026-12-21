import Capacity
import Example

namespace Orient
open Finset
variable {I J : Type} [DecidableEq I]

theorem Deletable.shift_fixed {i : I} {F : Family I} (h : Deletable i F) :
    shift i F = F := by
  refine eq_of_subset_of_card_le ?_ (shift_card _ _).symm.le
  intro z hz
  rcases (mem_shift _ _ _).mp hz with h₁ | ⟨hi,ht⟩
  · exact h₁.1
  · simpa [erase_insert hi] using h _ ht

theorem Deletable.expand_fixed {i : I} {F : Family I} (h : Deletable i F) :
    expand i F = F := by
  ext z
  rw [mem_expand]
  constructor
  · rintro (hz|⟨x,hx,rfl⟩)
    · exact hz
    · exact h _ hx
  · exact Or.inl

/-- Drop instructions for points that are already deletable in every factor. -/
theorem shorten (F : J → Family I) (s : Schedule I J) (hv : valid s)
    (U : Finset I) (done : ∀ i ∉ U, ∀ j, Deletable i (F j)) :
    ∃ t : Schedule I J, valid t ∧ t.length ≤ U.card ∧ run F t = run F s := by
  induction s generalizing F U with
  | nil => exact ⟨[], by simp [valid], by simp, rfl⟩
  | cons u s ih =>
    have tail : valid s := fun v h => hv v (List.mem_cons_of_mem _ h)
    by_cases h : u.1 ∈ U
    · have next : ∀ i ∉ U.erase u.1, ∀ j, Deletable i (step u.1 u.2 F j) := by
        intro i hi j
        by_cases e : i = u.1
        · subst i
          unfold step
          split
          · exact deletable_shift _ _
          · exact deletable_expand _ _
        · have he := done i (fun hh => hi (mem_erase.mpr ⟨e,hh⟩)) j
          unfold step
          split
          · exact he.shift_preserves _
          · exact he.expand_preserves _
      obtain ⟨t,ht,hl,he⟩ := ih _ tail _ next
      refine ⟨u::t,?_,?_,he⟩
      · intro v hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hv v List.mem_cons_self
        · exact ht v hmem
      · have lt := card_lt_card (erase_ssubset h)
        rw [List.length_cons]
        omega
    · have e : step u.1 u.2 F = F := by
        funext j
        unfold step
        split
        · exact (done _ h j).shift_fixed
        · exact (done _ h j).expand_fixed
      change ∃ t, valid t ∧ t.length ≤ U.card ∧ run F t = run (step u.1 u.2 F) s
      rw [e]
      exact ih F tail U done

theorem example_upper (s : Schedule (Fin 3) Bool) (hv : valid s) :
    (common (run examplePair s)).card ≤ 6 := by
  obtain ⟨t,ht,hl,he⟩ := shorten examplePair s hv univ (by simp)
  have le : t.length / 2 ≤ 1 := by
    have hu : (univ : Finset (Fin 3)).card = 3 := by decide
    omega
  rw [← he]
  refine (common_capacity _ t ht).trans ?_
  rw [example_card,example_card,Nat.max_self]
  exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (n := 2) (by decide) le)

end Orient
