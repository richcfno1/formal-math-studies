import USP.Main

/-!
# A single fixed integral tensor suffices

All 27 entries of the starting tensor are either 1 or 2. Control the
precision by repeating columns. This realizes the arithmetic comparison
using only tensor powers and simultaneous coordinate restrictions.
-/
namespace SUSP.Arithmetic
noncomputable section

variable {R C : Type} [Fintype C]

def repeatCols (q : ℕ) (p : R → C → Family) (i : R) (v : C × Fin q) := p i v.1

def fixed : Tensor Family := localTensor 1

theorem fixed_power (q : ℕ) (p : R → C → Family) :
    restrictedPower fixed (repeatCols q p) = restrictedPower (localTensor q) p := by
  funext a b c
  unfold restrictedPower
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro v _
  simp only [repeatCols, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold fixed localTensor
  split
  · exact one_pow _
  · simp [radix]

variable [Fintype R]

theorem fixed_readBlock {q : ℕ} (hq : Wide R q) (p : R → C → Family)
    (b : ℕ) (k err : ℤ) (herr : |2 * err| < radix b) :
    readBlock q b (radix b * (offPermanent (restrictedPower fixed (repeatCols q p)) +
      radix q * k) + err) = (Nat.card (Alternative (survives p)) : ℤ) := by
  rw [fixed_power]
  exact readBlock_count hq (localTensor_isLift q) p b k err herr

theorem fixed_criterion (p : R → C → Family) :
    Strong p ↔ radix (precision R) ∣
      offPermanent (restrictedPower fixed (repeatCols (precision R) p)) := by
  rw [fixed_power, Int.dvd_iff_emod_eq_zero]
  exact strong_iff_residue (precision_wide R) (localTensor_isLift _) p

/-- Input words describe a simultaneous coordinate restriction. The precision
is computed from the row count. The starting tensor is independent of both
the number of rows and the width. -/
def ZeroBlock : Set (ℕ × Cert.Table) :=
  {x | Cert.valid x ∧
    let q := precision (Fin x.2.length)
    radix q ∣ offPermanent (restrictedPower fixed (repeatCols q (Cert.puzzle x)))}

theorem zeroBlock_eq : ZeroBlock = Cert.StrongUSP := by
  ext x
  exact and_congr Iff.rfl (fixed_criterion (Cert.puzzle x)).symm

theorem zeroBlock_coNPComplete : Cslib.Complexity.coNPComplete Cert.encTable ZeroBlock := by
  rw [zeroBlock_eq]
  exact strongUSP_coNPComplete

end
end SUSP.Arithmetic
