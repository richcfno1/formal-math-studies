import Recurrence
import Discrepancy

namespace Complementary

theorem nonempty : ∃ a b r, Pair a b ∧ Indices a r :=
  ⟨A,B,R,solution,enumeration⟩

variable {a b r : ℕ → ℕ}

theorem unique_indices {s : ℕ → ℕ} (q : Indices a r) (v : Indices a s) : r=s := by
  have one_side {r s : ℕ → ℕ} (h : Indices a r) (g : Indices a s)
      (n : ℕ) (ih : ∀ i, i < n → r i = s i) : s n ≤ r n := by
    obtain ⟨j,hj⟩ := (g.exact_set _).mpr ((h.exact_set _).mp ⟨n,rfl⟩)
    by_cases le : n ≤ j
    · exact (g.increasing.monotone le).trans hj.le
    have eq : r j = r n := (ih _ (by omega)).trans hj
    exact False.elim (le (h.increasing.injective eq).ge)
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    exact Nat.le_antisymm (one_side v q n fun i h => (ih i h).symm)
      (one_side q v n ih)

/-- Conjecture 8 with the differences of the displayed sequence (10). -/
theorem conjecture8_indices (K : Type*) [Ring K] [CharZero K] (p : Pair a b) (q : Indices a r) :
    ¬ Recurrent K r ∧ Gaps r = {1,2,3,4,5} :=
  ⟨not_recurrent K p q,gap_set p q⟩

/-- The printed a-differences have a different set of values. -/
theorem printed_gaps (p : Pair a b) : Gaps a = {6,7,8} := by
  rw [(p.unique solution).1]
  ext d
  constructor
  · rintro ⟨n,rfl⟩
    have h := digit n
    have g := digit (n+1)
    simp only [A,Set.mem_insert_iff,Set.mem_singleton_iff]
    omega
  intro h
  simp at h
  rcases h with rfl | rfl | rfl
  · refine ⟨1,?_⟩
    dsimp [A]
    rw [approx_eq 6 2 (by decide),approx_eq 6 1 (by decide)]
    decide
  · refine ⟨2,?_⟩
    dsimp [A]
    rw [approx_eq 6 3 (by decide),approx_eq 6 2 (by decide)]
    decide
  · refine ⟨0,?_⟩
    dsimp [A]
    rw [approx_eq 6 1 (by decide),approx_eq 6 0 (by decide)]
    decide

theorem printed_false (p : Pair a b) : Gaps a ≠ {1,2,3,4,5} := by
  rw [printed_gaps p]
  intro e
  have h : (1:ℕ) ∈ ({6,7,8} : Set ℕ) := e.symm ▸ (by simp)
  simp at h

def indicator (a : ℕ → ℕ) (n : ℕ) : Bool := decide (a n = 7*n+4)

theorem indicator_eq (p : Pair a b) : indicator a = bit := by
  funext n
  apply Bool.eq_iff_iff.mpr
  simpa [indicator] using mark p n

theorem all_bases (p : Pair a b) (B : ℕ) (hB : 2 ≤ B) :
    (kernel B (indicator a)).Infinite := by
  rw [indicator_eq p]
  exact kernel_infinite B hB

/-- Cubic bound uniform in both the start and the step of the progression. -/
theorem arithmetic (p : Pair a b) {u : ℕ} (hu : u%3 ≠ 0) (v N : ℕ) :
    (5*((∑ i ∈ Finset.range N, (indicator a (u*i+v)).toNat : ℕ) : ℤ)-2*N).natAbs^3 ≤
      6561*N^2 := by
  rw [indicator_eq p]
  exact uniform_power hu v N

end Complementary
