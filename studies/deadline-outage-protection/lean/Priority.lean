import Intervals
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Earlier deadlines have larger positive priority. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

def deadline (W : J → Finset ℕ) (i : J) := (W i).sup id

def Priority (W : J → Finset ℕ) (P : J → ℕ) : Prop :=
  (∀ i, 0 < P i) ∧ Function.Injective P ∧
  ∀ i j, deadline W i < deadline W j → P j < P i

theorem priority_exists (W : J → Finset ℕ) : ∃ P, Priority W P := by
  let L := univ.sup (deadline W)
  let N := Fintype.card J
  let a := fun i : J => (Fintype.equivFin J i).val
  have ha : ∀ i, a i < N := fun i => (Fintype.equivFin J i).isLt
  let P := fun i => (L - deadline W i)*N + a i + 1
  have early : ∀ i j, deadline W i < deadline W j → P j < P i := by
    intro i j e
    have cap : deadline W j ≤ L := le_sup (f := deadline W) (mem_univ j)
    have le : L - deadline W j + 1 ≤ L - deadline W i := by omega
    have h := Nat.mul_le_mul_right N le
    rw [Nat.add_mul, Nat.one_mul] at h
    have b := ha j
    unfold P
    omega
  refine ⟨P,fun _ => Nat.succ_pos _,?_,early⟩
  intro i j eq
  rcases lt_trichotomy (deadline W i) (deadline W j) with e|e|e
  · exact ((early _ _ e).ne eq.symm).elim
  · apply (Fintype.equivFin J).injective
    apply Fin.ext
    unfold P at eq
    rw [e] at eq
    exact Nat.add_left_cancel (Nat.succ.inj eq)
  exact ((early _ _ e).ne eq).elim

def Greedy (W : J → Finset ℕ) (E : Finset ℕ) (P : J → ℕ) (f : J → ℕ) : Prop :=
  Schedule W E f ∧ ∀ j t, t ∈ W j → t ∉ E → t < f j → ∃ i, f i = t ∧ P j < P i

def penalty (P f : J → ℕ) := ∑ i, f i * P i

omit [Fintype J] in
theorem delay (hw : Windows W) {P : J → ℕ} (hp : Priority W P)
    {f : J → ℕ} (s : Schedule W E f) {i j : J} (e : f i < f j)
    (le : P i ≤ P j) : f j ∈ W i := by
  have dt : deadline W j ≤ deadline W i :=
    le_of_not_gt fun lt => le.not_gt (hp.2.2 _ _ lt)
  have h : f j ≤ deadline W j := le_sup (f := id) (s.2 j).1
  obtain ⟨t,ht,eq⟩ := exists_mem_eq_sup _ ⟨_,(s.2 i).1⟩ id
  exact hw i _ (s.2 i).1 _ ht _ e.le ((h.trans dt).trans_eq eq)

theorem profitable {P f g : J → ℕ} {i j : J} (ij : i ≠ j)
    (e : f i < f j) (le : P i < P j)
    (gi : g i = f j) (gj : g j = f i)
    (same : ∀ k, k ≠ i → k ≠ j → g k = f k) :
    penalty P g < penalty P f := by
  classical
  let S : Finset J := {i,j}
  have split : ∀ h : J → ℕ, penalty P h =
      h i * P i + h j * P j + ∑ k ∈ Sᶜ, h k * P k := by
    intro h
    unfold penalty
    rw [← sum_add_sum_compl S]
    simp [S,ij]
  have eq : ∑ k ∈ Sᶜ, g k * P k = ∑ k ∈ Sᶜ, f k * P k := by
    refine sum_congr rfl fun k hk => ?_
    simp [S] at hk
    rw [same k hk.1 hk.2]
  rw [split,split,eq,gi,gj]
  apply Nat.add_lt_add_right
  have a := Nat.mul_lt_mul_of_pos_left le (show 0 < f j - f i by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at a
  have b := Nat.mul_le_mul_right (P i) e.le
  omega

end Outage
