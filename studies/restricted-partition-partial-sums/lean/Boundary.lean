import ShortTests
open Finset
namespace PartialSums

def Universal (b p : ℕ) : Prop :=
  ∀ (m : ℕ) (K : Fin m → ℕ), Rows b p univ K → (Survives b p univ K ↔ Test b p univ K)

theorem radix_ok {p b : ℕ} (hp : 2 ≤ p) (hb : 2 ≤ b) : Allowed b p b := by
  rintro (_|j)
  · simp [show 0 < p by omega]
  · rw [tail,Nat.div_self (by omega : 0 < b)]
    exact validLow (show 1 < b by omega) hp _

theorem testTwo {p b : ℕ} (hp : 2 ≤ p) (hb : 2 ≤ b) (K : Fin 2 → ℕ)
    (h0 : Allowed b p (K 0)) (h1 : Allowed b p (K 1))
    (h2 : Allowed b p (K 0+K 1)) : Test b p univ K := by
  intro s _
  have hall : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = univ := by
    revert s
    decide
  rcases hall with h|h|h|h <;> subst s
  · rw [sum_empty]; exact validLow (by omega) (by omega)
  · simp_all only [sum_singleton]
  · simp_all only [sum_singleton]
  · rw [Fin.sum_univ_two]
    exact h2

theorem hidden {p b : ℕ} (hp : p.Prime) (hpb : p ≤ b) (hl : b+1 < 2*p) :
    ∃ K : Fin 2 → ℕ, Test b p univ K ∧ ¬Survives b p univ K := by
  let K : Fin 2 → ℕ := fun i => if i = 0 then p-1 else b+1-p
  have h := hp.two_le
  have h0 : K 0 = p-1 := rfl
  have h1 : K 1 = b+1-p := rfl
  have hl0 : K 0 < p := by omega
  have hl1 : K 1 < p := by omega
  have he : K 0 + K 1 = b := by omega
  have ht := testTwo h (h.trans hpb) K (validLow (hl0.trans_le hpb) hl0)
    (validLow (hl1.trans_le hpb) hl1) (by rw [he]; exact radix_ok h (h.trans hpb))
  refine ⟨K,ht,fun hs => ?_⟩
  have hh := ((criterion (h.trans hpb) hp ht.rows).mp hs) 0
  rw [Fin.sum_univ_two,units,units,Nat.mod_eq_of_lt (hl0.trans_le hpb),
    Nat.mod_eq_of_lt (hl1.trans_le hpb),he] at hh
  omega

theorem threshold {p b : ℕ} (hp : p.Prime) (hpb : p ≤ b) : Universal b p ↔ 2*p ≤ b+1 := by
  refine ⟨fun h => ?_,fun h _ _ hr => all_iff hp h hr⟩
  by_contra! hc
  obtain ⟨K,ht,hn⟩ := hidden hp hpb hc
  exact hn ((h _ K ht.rows).mpr ht)

end PartialSums
