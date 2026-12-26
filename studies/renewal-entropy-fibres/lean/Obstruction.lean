import Precision

/-!
# Why the mass constraint matters

Two different finite binary masks give a signed polynomial with a triple
zero at q. The three identities below are exact multiples of the cubic.
-/

open Finset
noncomputable section
namespace Renewal

def indicator (A : Finset ℕ) : Mask := fun i => decide (i ∈ A)

def leftSet : Finset ℕ :=
  {0, 4, 5, 6, 8, 10, 17, 26, 27, 38}
def rightSet : Finset ℕ :=
  {1, 2, 3, 9, 11, 14, 16, 18, 19, 21, 22, 23, 25, 28, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41}

theorem moment_indicator (q : ℝ) (A : Finset ℕ) (k : ℕ) :
    moment q (indicator A) k = ∑ i ∈ A, ((i+1 : ℕ) : ℝ)^k * q^(i+1) := by
  rw [moment,tsum_eq_sum (s := A)]
  · apply sum_congr rfl
    intro i hi
    simp [term,bit,indicator,hi]
  intro i hi
  simp [term,bit,indicator,hi]

variable {q : ℝ}

set_option maxHeartbeats 1500000 in
theorem unrestricted_0 (h : Plastic q) :
    moment q (indicator leftSet) 0 = moment q (indicator rightSet) 0 := by
  rw [moment_indicator,moment_indicator]
  norm_num [leftSet,rightSet,sum_insert]
  linear_combination (- q^1 + q^2 + q^4 - q^9 + q^10 - 2*q^11 + q^12 - q^13 - q^14
    + q^15 - 2*q^16 + q^17 - 2*q^18 - 2*q^21 + q^22 - q^23 - q^27 - q^28 - 2*q^30 - q^32
    - q^33 - q^35 - q^39) * h.2

set_option maxHeartbeats 1500000 in
theorem unrestricted_1 (h : Plastic q) :
    moment q (indicator leftSet) 1 = moment q (indicator rightSet) 1 := by
  rw [moment_indicator,moment_indicator]
  norm_num [leftSet,rightSet,sum_insert]
  linear_combination (- q^1 + 2*q^2 + 2*q^3 + 5*q^4 - q^5 + q^6 - 3*q^7 - 11*q^9
    + 7*q^10 - 22*q^11 + 8*q^12 - 15*q^13 - 14*q^14 + 8*q^15 - 29*q^16 + 11*q^17
    - 39*q^18 + q^19 - 8*q^20 - 38*q^21 + 15*q^22 - 23*q^23 + q^24 - 8*q^25 + 4*q^26
    - 34*q^27 - 32*q^28 - q^29 - 66*q^30 - 2*q^31 - 35*q^32 - 35*q^33 - 3*q^34 - 35*q^35
    - 2*q^36 - q^37 + q^38 - 42*q^39) * h.2

set_option maxHeartbeats 1500000 in
theorem unrestricted_2 (h : Plastic q) :
    moment q (indicator leftSet) 2 = moment q (indicator rightSet) 2 := by
  rw [moment_indicator,moment_indicator]
  norm_num [leftSet,rightSet,sum_insert]
  linear_combination (- q^1 + 4*q^2 + 8*q^3 + 19*q^4 - 13*q^5 - 9*q^6 - 43*q^7 - 22*q^8
    - 133*q^9 + 35*q^10 - 276*q^11 + 46*q^12 - 241*q^13 - 230*q^14 + 30*q^15 - 471*q^16
    + 89*q^17 - 765*q^18 - 21*q^19 - 276*q^20 - 786*q^21 + 187*q^22 - 533*q^23 - 23*q^24
    - 346*q^25 + 120*q^26 - 1098*q^27 - 1010*q^28 - 137*q^29 - 2108*q^30 - 186*q^31
    - 1221*q^32 - 1205*q^33 - 251*q^34 - 1201*q^35 - 160*q^36 - 83*q^37 + 83*q^38
    - 1764*q^39) * h.2

theorem normalization_essential (h : Plastic q) :
    ∃ a b : Mask, a ≠ b ∧ ¬Normal q a ∧ ¬Normal q b ∧
      moment q a 0 = moment q b 0 ∧ moment q a 1 = moment q b 1 ∧
      moment q a 2 = moment q b 2 := by
  have hn : indicator leftSet ≠ indicator rightSet := by
    intro e
    have htf : true = false := congrFun e 0
    contradiction
  refine ⟨_,_,hn,?_,?_,unrestricted_0 h,unrestricted_1 h,unrestricted_2 h⟩
  · intro hl
    exact hn (identify h hl ((unrestricted_0 h).symm.trans hl)
      (unrestricted_1 h) (unrestricted_2 h))
  intro hr
  exact hn (identify h ((unrestricted_0 h).trans hr) hr
    (unrestricted_1 h) (unrestricted_2 h))

end Renewal
