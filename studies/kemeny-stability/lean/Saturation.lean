import Odds

/-! Equality in the charging argument forces two different kinds of rigidity. -/
namespace Kemeny
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {f : V → V}

/-- No supported tour beats the odds estimate. Used only when the excess is below one. -/
def Tight (P : V → V → ℝ) : Prop :=
  ∀ f ∈ supported P, Fintype.card V * excess P ≤ odds P f * price (Fintype.card V) (excess P)

theorem tight_lower (hp : Law P) (hd : 0 < oneMass P) (ht : Tight P)
    (hf : f ∈ supported P) :
    wt P f * (Fintype.card V * excess P) ≤ bill P f :=
  le_trans (mul_le_mul_of_nonneg_left (ht _ hf) (wt_nonneg hp _)) (bill_lower hp hd hf)

theorem tight_balance (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1) (ht : Tight P) :
    ∑ f ∈ supported P, bill P f = ∑ f ∈ supported P, wt P f * (Fintype.card V * excess P) :=
  le_antisymm (bill_upper hp hd hx) (sum_le_sum fun _ hf => tight_lower hp hd ht hf)

theorem tight_bill (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1) (ht : Tight P)
    (hf : f ∈ supported P) :
    wt P f * (odds P f * price (Fintype.card V) (excess P)) = bill P f := by
  have e := (sum_eq_sum_iff_of_le (s := supported P) (fun _ h => tight_lower hp hd ht h)).mp
    (tight_balance hp hd hx ht).symm _ hf
  exact le_antisymm (bill_lower hp hd hf)
    (e ▸ mul_le_mul_of_nonneg_left (ht f hf) (wt_nonneg hp f))

theorem tight_steps (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1)
    (hx0 : 0 < excess P) (ht : Tight P) (hf : f ∈ supported P)
    (i j : V) (hij : 0 < P i j) : j = f i ∨ j = f (f i) := by
  by_cases hj : j = f i
  · exact Or.inl hj
  have he := tight_bill hp hd hx ht hf
  rw [baseline hp hf, bill] at he
  have lower (k l : V) (hl : l ∈ univ.erase (f k)) :
      wt P (change f k l) * price (Fintype.card V) (excess P) ≤
        wt P (change f k l) * cost (excess P) (change f k l) :=
    mul_le_mul_of_nonneg_left
      (redirect_min (mem_supported.mp hf).1 _ _ (mem_erase.mp hl).1 hx0.le) (wt_nonneg hp _)
  have hi := (sum_eq_sum_iff_of_le (fun k _ => sum_le_sum (lower k))).mp he i (mem_univ _)
  have eq := (sum_eq_sum_iff_of_le (lower i)).mp hi j (mem_erase.mpr ⟨hj, mem_univ _⟩)
  have hw : 0 < wt P (change f i j) := by
    rw [wt_change hp hf]
    exact mul_pos (mem_supported.mp hf).2 (div_pos hij (step_pos hp hf i))
  exact Or.inr (redirect_eq (mem_supported.mp hf).1 _ _ hj hx0
    (mul_left_cancel₀ hw.ne' eq.symm))

/-- Equality leaves no positive-cost map outside the disjoint one-row images. -/
theorem tight_coverage (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1) (ht : Tight P)
    {g : V → V} (hg : g ∉ supported P) (hw : 0 < wt P g * cost (excess P) g) :
    ∃ f ∈ supported P, ∃ i j, g = change f i j := by
  by_contra! hn
  let C (a : V → V) := wt P a * cost (excess P) a
  let C' (a : V → V) := C a - (if g = a then C g else 0)
  have hnneg (a : V → V) (ha : a ∉ supported P) : 0 ≤ C' a := by
    by_cases h : g = a
    · simp [C', h]
    simp only [C', ite_eq_right h, sub_zero]
    exact le_trans (mul_nonneg (sub_nonneg.mpr hx.le)
      (mul_nonneg (wt_nonneg hp a) (Nat.cast_nonneg _))) (outside_bound hp ha _)
  have hsum : ∑ f ∈ supported P, bill P f =
      ∑ f ∈ supported P, ∑ i, ∑ j ∈ univ.erase (f i), C' (change f i j) := by
    refine sum_congr rfl fun f hf => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [C', C, hn f hf i j]
  have h := hsum.trans_le (redirect_sum P C' hnneg)
  rw [tight_balance hp hd hx ht, ← balance hd] at h
  simp only [C', sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_compl.mpr hg), C] at h
  linarith

end
end Kemeny
