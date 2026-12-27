import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith

/-!
The first packet at vertex i costs c i and every further packet costs m.
A price t supporting a cheapest allocation can be chosen to be integral.
-/

namespace Bundle
open Finset

variable {V : Type} [Fintype V]

/-- Choose exactly p first packets, cutting through ties at the marginal price. -/
theorem packet_selection {m p : ℤ} {c : V → ℤ}
    (hp : 1 ≤ p) (hn : p ≤ Fintype.card V)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ m) :
    ∃ (s : Finset V) (t : ℤ), (s.card : ℤ) = p ∧ 1 ≤ t ∧ t ≤ m ∧
      (∀ i, c i < t → i ∈ s) ∧ (∀ i ∈ s, c i ≤ t) := by
  let F := fun u : ℤ => univ.filter fun i => c i ≤ u
  let P := fun u : ℤ => p.toNat ≤ (F u).card
  have hlow : ∀ u, P u → 1 ≤ u := by
    intro u h
    unfold P at h
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (F u).card by omega)
    exact (hc i).1.trans (mem_filter.mp hi).2
  have hhigh : P m := by
    have he : F m = univ := by ext i; simp [F, (hc i).2]
    unfold P
    rw [he, card_univ]
    omega
  obtain ⟨t, ht, hmin⟩ := Int.exists_least_of_bdd (P := P) ⟨1, hlow⟩ ⟨m, hhigh⟩
  have hsmall : (F (t - 1)).card ≤ p.toNat := by
    by_contra! h
    have := hmin (t - 1) h.le
    omega
  have hsub : F (t - 1) ⊆ F t := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.trans (by omega)⟩
  obtain ⟨s, hs, hs', he⟩ := exists_subsuperset_card_eq hsub hsmall ht
  refine ⟨s, t, by omega, hlow t ht, hmin m hhigh, ?_, ?_⟩
  · intro i hi
    exact hs (mem_filter.mpr ⟨mem_univ i, by omega⟩)
  · exact fun i hi => (mem_filter.mp (hs' hi)).2

variable [DecidableEq V] [Nonempty V]

/-- Joint attainment of the allocation cost and the threshold bound. The price
is m when more packets than vertices are requested. -/
theorem packet_duality {m p : ℤ} {c : V → ℤ}
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ m) :
    ∃ (b : V → ℤ) (t : ℤ), (∀ i, 0 ≤ b i) ∧ (∑ i, b i) = p ∧ 1 ≤ t ∧ t ≤ m ∧
      (∑ i, max 0 (m * (b i - 1) + c i)) = p * t - ∑ i, max 0 (t - c i) := by
  by_cases hn : p ≤ Fintype.card V
  · obtain ⟨s, t, he, ht, htm, hs, hs'⟩ := packet_selection hp hn hc
    let b := fun i => if i ∈ s then (1 : ℤ) else 0
    have hb : ∑ i, b i = p := by simp [b, he]
    refine ⟨b, t, fun i => by unfold b; split <;> omega, hb, ht, htm, ?_⟩
    rw [← hb, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hci := hc i
    by_cases hi : i ∈ s
    · have := hs' i hi
      simp only [b, ite_eq_left hi, sub_self, mul_zero, zero_add, one_mul]
      omega
    · have := mt (hs i) hi
      simp only [b, ite_eq_right hi, zero_sub, mul_neg, mul_one, zero_mul]
      omega
  · obtain ⟨v⟩ := ‹Nonempty V›
    let b := fun i => 1 + if i = v then p - (Fintype.card V : ℤ) else 0
    have hpos : ∀ i, 1 ≤ b i := by intro i; unfold b; split <;> omega
    have hb : ∑ i, b i = p := by
      simp [b, sum_add_distrib]
    refine ⟨b, m, fun i => le_trans (by decide) (hpos i), hb, hm, le_rfl, ?_⟩
    rw [← hb, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hci := hc i
    have hnon : 0 ≤ m * (b i - 1) + c i := by nlinarith [hpos i]
    rw [max_eq_right hnon, max_eq_right (sub_nonneg.mpr hci.2)]
    linarith

end Bundle
