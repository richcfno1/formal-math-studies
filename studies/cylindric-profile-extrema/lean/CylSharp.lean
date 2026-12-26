import CylParity

/-!
# Sharpness at every circumference

Move one of the two marks in a regular profile one site closer to
the other mark, shortening the shorter of the two complementary arcs.
This realizes every exceptional degree in the uniform maximum test.
-/

namespace Cylinder
open Finset
variable {h : ℕ}

def near (h : ℕ) : Profile 2 h where
  p i := i / 2 * h + i % 2 * (h/2-1)
  origin := by simp
  mono := by
    apply monotone_nat_of_le_succ
    intro i
    change i/2*h + i%2*(h/2-1) ≤ (i+1)/2*h + (i+1)%2*(h/2-1)
    by_cases he : i%2 = 0
    · rw [he, show (i+1)%2 = 1 by omega, show (i+1)/2 = i/2 by omega, zero_mul]
      omega
    rw [show i%2 = 1 by omega, show (i+1)%2 = 0 by omega, show (i+1)/2 = i/2+1 by omega,
      add_mul, one_mul, one_mul, zero_mul]
    omega
  period i := by
    rw [show (i+2)/2 = i/2+1 by omega, show (i+2)%2 = i%2 by omega, add_mul, one_mul]
    omega

theorem near_gaps (h : ℕ) :
    gaps (near h) 0 1 = h/2-1 ∧ gaps (near h) 1 1 = h - (h/2-1) := by
  simp [gaps,near]

theorem near_unbalanced (hh : 2 ≤ h) : ¬ Balanced (near h) := by
  intro he
  have := he 1 (by decide) 1 (by decide) 0 (by decide)
  have := near_gaps h
  omega

theorem near_prefix {t : ℕ} (ht : t < (2+h)/2) :
    delta (regular (by decide : 0 < 2) h) (near h) t = 0 := by
  let B := regular (by decide : 0 < 2) h
  have he : ∑ r ∈ range 2, rankCost B r t = ∑ r ∈ range 2, rankCost (near h) r t := by
    refine sum_congr rfl fun r hr => ?_
    rcases (by have := mem_range.mp hr; omega : r = 0 ∨ r = 1) with rfl | rfl
    · simp [rankCost,arc,gaps]
    rw [low_exact B (regular_balanced _ _) (by decide), one_mul, Nat.sub_eq_zero_of_le
      (show 2*(t-1) ≤ h by omega)]
    have := near_gaps h
    simp only [rankCost, sum_range_succ, sum_range_zero, arc]
    omega
  have hs := (spectral_identity B t).trans (spectral_identity (near h) t).symm
  rw [he] at hs
  exact sub_eq_zero.mpr (congrArg Int.ofNat (Nat.add_right_cancel hs))

theorem sharp (hh : 2 ≤ h) (n : ℕ) :
    count (regular (by decide : 0 < 2) h) n = count (near h) n ↔
      n+1 < (2+h)/2 ∨ 2*n = 2+h := by
  let B := regular (by decide : 0 < 2) h
  have hk : 0 < 2 := by decide
  have hab := rank_order B (near h) (balanced_order B _ (regular_balanced _ _))
  constructor
  · intro he
    by_contra! hn
    have ha := (maximum_test (near h) hk (by omega) (n := n) (by omega)
      (Or.inl hn.2.symm)).mp he
    exact near_unbalanced hh ha
  · intro hn
    apply (tie_test B (near h) hk (by omega) hab n).mpr
    refine ⟨fun j hj => near_prefix (by omega), ?_, Or.inr ?_⟩
    · rcases hn with hl | he
      · exact near_prefix hl
      rw [← delta_symm _ _ (show n+1 ≤ 2+h by omega)]
      exact near_prefix (by omega)
    · exact (regular_unit (show 2 ≤ 2 by decide)).trans (min_eq_left hh)

theorem lower_two :
    ¬ Packed (regular (by decide : 0 < 2) 2) ∧
    count (regular (by decide : 0 < 2) 2) 2 = count (clump (by decide : 0 < 2) 2) 2 := by
  constructor
  · intro he
    have := packed_unit _ (by decide : 2 ≤ 2) (by decide : 0 < 2) he
    rw [regular_unit (by decide : 2 ≤ 2)] at this
    omega
  have hp : Packed (near 2) := by
    intro r hr i hi
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide
  exact ((sharp (by decide : 2 ≤ 2) 2).mpr (Or.inr rfl)).trans
    (same_counts _ _ ((packed_iff _ _ (by decide) (clump_packed _ _)).mpr hp) 2)

end Cylinder
