import Digits
open Finset
namespace PartialSums

variable {ι : Type} {s t : Finset ι} {b p : ℕ} {K : ι → ℕ}
def Rows (b p : ℕ) (s : Finset ι) (K : ι → ℕ) := ∀ i ∈ s, Allowed b p (K i)
def Clear (b p : ℕ) (s : Finset ι) (K : ι → ℕ) := ∀ j, (∑ i ∈ s, digit b (K i) j) < p
def drop (b : ℕ) (K : ι → ℕ) (i : ι) := K i / b
def mass (b : ℕ) (s : Finset ι) (K : ι → ℕ) := ∑ i ∈ s, K i % b

theorem Rows.sub (h : Rows b p s K) (hst : t ⊆ s) : Rows b p t K :=
  fun _ hi => h _ (hst hi)

theorem Rows.shrink (h : Rows b p s K) : Rows b p s (drop b K) :=
  fun _ hi => shift (h _ hi)

theorem Clear.sub (h : Clear b p s K) (hst : t ⊆ s) : Clear b p t K :=
  fun j => lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hst (by intros; omega)) (h j)

theorem parts : s.sum K = mass b s K + b * s.sum (drop b K) := by
  unfold mass drop
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (Nat.mod_add_div _ _).symm

theorem clearStep : Clear b p s K ↔ mass b s K < p ∧ Clear b p s (drop b K) := by
  constructor
  · intro h
    exact ⟨by simpa [mass] using h 0,fun j => by simpa only [tail,drop] using h (j+1)⟩
  · rintro ⟨h,u⟩ (_|j)
    · simpa [mass] using h
    · simpa only [tail,drop] using u j

theorem smaller (hb : 2 ≤ b) (hn : 0 < s.sum K) : s.sum (drop b K) < s.sum K := by
  have h := parts (b:=b) (s:=s) (K:=K)
  have hl := Nat.mul_le_mul_right (s.sum (drop b K)) hb
  omega

theorem columnEq (hb : 2 ≤ b) (hp : p ≤ b) (hc : Clear b p s K) (j : ℕ) :
    digit b (s.sum K) j = ∑ i ∈ s, digit b (K i) j := by
  have _ := hb
  induction j generalizing K with
  | zero =>
    have hl := (clearStep.mp hc).1.trans_le hp
    simp only [units]
    rw [parts (b:=b) (s:=s) (K:=K),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]
    rfl
  | succ j ih =>
    obtain ⟨hl,hu⟩ := clearStep.mp hc
    simp only [tail]
    rw [parts (b:=b) (s:=s) (K:=K),Nat.add_mul_div_left _ _ (by omega : 0<b),
      Nat.div_eq_of_lt (hl.trans_le hp),zero_add]
    exact ih hu

theorem totalOK (hb : 2 ≤ b) (hp : p ≤ b) (hc : Clear b p s K) :
    Allowed b p (s.sum K) :=
  fun j => (columnEq hb hp hc j).trans_lt (hc j)

end PartialSums
