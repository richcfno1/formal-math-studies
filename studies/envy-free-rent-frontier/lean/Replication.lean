import Spectra

/-! Realization of all weighted upper-set spectra at any chosen reserve.
Replication here expands integer weights in unary. -/
namespace Rent
open Finset

variable {I : Type}

abbrev Copies (w : I → ℕ) := (i : I) × Fin (w i)

def reports [DecidableEq I] (w : I → ℕ) (R : I → I → Prop) [DecidableRel R]
    (r : ℤ) (x y : Copies w) : ℤ :=
  if x = y then r+1 else if R x.1 y.1 then 1 else 0

variable [DecidableEq I] [Fintype I] {R : I → I → Prop} [DecidableRel R] {w : I → ℕ} {r : ℤ}

theorem copy_rule (hr : 0 ≤ r) (x : Copies w → ℤ) (hi : Inside 0 1 x) :
    Robust (reports w R r) r x ↔ ∀ i j : Copies w, R i.1 j.1 → x i ≤ x j := by
  rw [robust_iff hr]
  constructor
  · intro h i j hij
    by_cases he : i = j
    · rw [he]
    · have hh := h i j
      simp only [margin, reports,ite_true,ite_eq_right he,ite_eq_left hij] at hh
      omega
  · intro h i j
    by_cases he : i = j
    · simp [he,margin]
    simp only [margin,reports,ite_true,ite_eq_right he]
    split
    next hij =>
      have := h i j hij
      omega
    next =>
      have hj : 0 ≤ x j := hi.1 j
      have hi' : x i ≤ 1 := hi.2 i
      omega


omit [DecidableEq I] in
theorem copy_total (z : I → ℤ) :
    total (fun i : Copies w => z i.1) = ∑ i, (w i : ℤ) * z i := by
  unfold total
  rw [Fintype.sum_sigma]
  simp

/-- A reflexive relation and arbitrary positive weights suffice. No
transitivity or antisymmetry is needed on the input. -/
theorem realization (hr : 0 ≤ r) (hw : ∀ i, 0 < w i) (hrf : ∀ i, R i i) (T : ℤ) :
    (∃ x, Robust (reports w R r) r x ∧ Inside 0 1 x ∧ total x = T) ↔
    ∃ z, Binary R z ∧ (∑ i, (w i : ℤ) * z i) = T := by
  constructor
  · rintro ⟨x,hx,hi,rfl⟩
    have h := (copy_rule (R := R) hr x hi).mp hx
    let f := fun i => (⟨i,⟨0,hw i⟩⟩ : Copies w)
    let z := fun i => x (f i)
    have he : (fun i : Copies w => z i.1) = x := by
      funext i
      exact le_antisymm (h (f i.1) i (hrf i.1)) (h i (f i.1) (hrf i.1))
    refine ⟨z,⟨fun i => ⟨hi.1 (f i),hi.2 (f i)⟩,fun i j hij => h (f i) (f j) hij⟩,?_⟩
    rw [← copy_total,he]
  · rintro ⟨z,⟨hz,hm⟩,rfl⟩
    let x := fun i : Copies w => z i.1
    have hi : Inside 0 1 x := ⟨fun i => (hz i.1).1,fun i => (hz i.1).2⟩
    exact ⟨x,(copy_rule (R := R) hr x hi).mpr (fun i j hij => hm _ _ hij),hi,copy_total z⟩

end Rent
