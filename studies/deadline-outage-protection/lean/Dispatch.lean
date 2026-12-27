import Priority
import Mathlib.Logic.Equiv.Basic

/-! A feasible offline assignment has the same online priority realization. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

variable {P f : J → ℕ}

theorem cheapest_schedule (h : Feasible W E) (P : J → ℕ) :
    ∃ f, Schedule W E f ∧ ∀ g, Schedule W E g → penalty P f ≤ penalty P g := by
  classical
  have e : ∃ d, ∃ g, Schedule W E g ∧ penalty P g = d := by
    obtain ⟨g,hg⟩ := h
    exact ⟨_,g,hg,rfl⟩
  obtain ⟨g,hg,eq⟩ := Nat.find_spec e
  exact ⟨g,hg,fun k hk => eq.trans_le (Nat.find_min' e ⟨k,hk,rfl⟩)⟩

theorem busy (hp : ∀ j, 0 < P j) (s : Schedule W E f)
    (opt : ∀ g, Schedule W E g → penalty P f ≤ penalty P g)
    {j : J} {t : ℕ} (ht : t ∈ W j) (he : t ∉ E) (lt : t < f j) : ∃ i, f i = t := by
  classical
  by_contra! empty
  let g := fun i => if i = j then t else f i
  have good : Schedule W E g := by
    constructor
    · intro i k e
      unfold g at e
      split_ifs at e with a b
      · exact a.trans b.symm
      · exact (empty _ e.symm).elim
      · exact (empty _ e).elim
      exact s.1 e
    intro i
    by_cases e : i = j
    · subst i
      exact ⟨by simpa [g] using ht, by simpa [g] using he⟩
    simpa [g,e] using s.2 i
  refine (opt g good).not_gt (sum_lt_sum ?_ ⟨j,mem_univ _,?_⟩)
  · intro i _
    apply Nat.mul_le_mul_right
    unfold g
    split
    · subst i
      exact lt.le
    exact le_rfl
  exact Nat.mul_lt_mul_of_pos_right (by simpa [g] using lt) (hp j)

theorem edf (hw : Windows W) (hp : Priority W P) : Feasible W E ↔ ∃ f, Greedy W E P f := by
  classical
  refine ⟨?_,fun ⟨f,hf⟩ => ⟨f,hf.1⟩⟩
  intro h
  obtain ⟨f,s,opt⟩ := cheapest_schedule h P
  refine ⟨f,s,?_⟩
  intro j t ht he lt
  obtain ⟨i,rfl⟩ := busy hp.1 s opt ht he lt
  refine ⟨i,rfl,?_⟩
  by_contra! le
  have ne : i ≠ j := fun eq => lt.ne (congrArg f eq)
  have le' := lt_of_le_of_ne le (fun e => ne (hp.2.1 e))
  let g := f ∘ Equiv.swap i j
  have good : Schedule W E g := by
    refine ⟨s.1.comp (Equiv.swap i j).injective,?_⟩
    intro k
    by_cases a : k = i
    · subst k
      simp only [g,Function.comp_apply,Equiv.swap_apply_left]
      exact ⟨delay hw hp s lt le,(s.2 j).2⟩
    by_cases b : k = j
    · subst k
      simp only [g,Function.comp_apply,Equiv.swap_apply_right]
      exact ⟨ht,he⟩
    simpa [g,Equiv.swap_apply_of_ne_of_ne a b] using s.2 k
  exact (opt g good).not_gt (profitable ne lt le' (by simp [g]) (by simp [g])
    (by intro k a b; simp [g,Equiv.swap_apply_of_ne_of_ne a b]))

end Outage
