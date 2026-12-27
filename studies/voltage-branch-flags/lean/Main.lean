import Euler
import Unmark
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def singletonTest (k : Type*) [Field k] [Module k V] (z : V) (r : ℕ) : Test k V :=
  ⟨.fixed z, fun _ => r⟩

theorem singleton_count [Fintype V] (H : Plane k V) (z : V) (r : ℕ) :
    (words H [singletonTest k z r]).card = if r = ht (adjoin H z) then 1 else 0 := by
  rw [words, prepend_card]
  simp only [lot, singletonTest, values, watch, records, signature, List.mem_singleton, sup_bot_eq,
    forall_eq, words, Finset.card_singleton, Finset.filter_singleton]
  by_cases h : r = ht (adjoin H z) <;> simp [h]

theorem fixed_obstruction [Fintype V] (H J : Plane k V)
    (z : V) (he : ht H = ht J) (ha : z ∈ H) (hb : z ∉ J) :
    (words H [singletonTest k z (ht H)]).card = 1 ∧
    (words J [singletonTest k z (ht H)]).card = 0 := by
  rw [singleton_count, singleton_count, adjoin_of_mem ha, ht_adjoin, ite_eq_right hb, he]
  simp

theorem first_branch_obstruction [Fintype V] (H : Plane k V) (u : Entry k V)
    (hm : u.band.punctured = true) : balanced H [u] 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro xs hx
  obtain ⟨ha, he⟩ := Finset.mem_filter.mp hx
  have h := actual_branches H [u] (by simpa using hm) ha
  obtain ⟨ys, y, rfl, hy, _, _⟩ := lists_last H [] u ha
  have : ys = [] := by simpa [lists, registry, words] using hy
  simp [this] at he h
  exact h he

theorem cover_exists (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Fintype V]
    (g : ℕ) (a b : List (Entry (ZMod p) V)) (ho : ordered (a ++ b))
    (ha : a.length = 2 * g) (hb : ∀ u ∈ b, u.band.punctured = true) :
    (∃ xs ys, xs ∈ lists ⊥ a ∧ ys ∈ lists (sheets p xs) b ∧ presentation g xs ys) ↔
      finish (finish 0 a) b = finrank (ZMod p) V ∧
      0 < score ⊥ (fun _ => 0) (registry a) ∧
      0 < charged (aggregate ⊥ (poles a)) (finish 0 a) 0 b := by
  have e : (∃ xs ys, xs ∈ lists ⊥ a ∧ ys ∈ lists (sheets p xs) b ∧ presentation g xs ys) ↔
      (transitiveWords p (surface a b)).Nonempty := by
    constructor
    · rintro ⟨xs, ys, hx⟩
      exact ⟨_, (surface_mem p g a b ha hb xs ys).mpr hx⟩
    · rintro ⟨zs, hz⟩
      obtain ⟨xs, ys, rfl⟩ := surface_shape p _ _ hz
      exact ⟨xs, ys, (surface_mem p g a b ha hb xs ys).mp hz⟩
  rw [e, ← Finset.card_pos, surface_formula p a b ho]
  split <;> simp_all

end Ramification
