import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The binary simplex array before deleting a matching -/

namespace Amplify

open Finset

variable {n m : ℕ}

def codeDot (x y : Fin n → ZMod 2) : ZMod 2 := ∑ i, x i * y i

def codeBit (x : ZMod 2) : ℕ := if x = 1 then 1 else 0

theorem code_dot_swap (x y : Fin n → ZMod 2) : codeDot x y = codeDot y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem code_dot_add (x y z : Fin n → ZMod 2) :
    codeDot (x + y) z = codeDot x z + codeDot y z := by
  simp only [codeDot, Pi.add_apply, add_mul, sum_add_distrib]

theorem code_flip :
    ∀ x : ZMod 2, codeBit (x + 1) + codeBit x = 1 := by decide

theorem code_pair_bits :
    ∀ x y : ZMod 2, 2 * (if x = 1 ∧ y ≠ 1 then 1 else 0) + codeBit y =
      codeBit x + codeBit (x + y) := by decide

theorem code_majority_bits :
    ∀ x y z : ZMod 2,
      2 * (if (x = 1 ∧ y = 1 ∨ x = 1 ∧ z = 1) ∨ y = 1 ∧ z = 1 then 1 else 0) +
        codeBit (x + y + z) = codeBit x + codeBit y + codeBit z := by decide

/-- Translation by an appropriate unit vector interchanges the two level sets. -/
theorem code_balance (x : Fin n → ZMod 2) (hx : x ≠ 0) :
    2 * (∑ y, codeBit (codeDot x y)) = 2 ^ n := by
  have hex : ∃ i, x i ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  obtain ⟨i, hi⟩ := hex
  let v : Fin n → ZMod 2 := fun j => if i = j then 1 else 0
  have hv : codeDot v x = 1 := by
    have he : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    simp [codeDot, v, ite_mul, he _ hi]
  have hf (y : Fin n → ZMod 2) :
      codeBit (codeDot x (y + v)) + codeBit (codeDot x y) = 1 := by
    rw [code_dot_swap x (y + v), code_dot_add, hv, code_dot_swap y x]
    exact code_flip _
  have h : (∑ y, codeBit (codeDot x (y + v))) = ∑ y, codeBit (codeDot x y) :=
    Equiv.sum_comp (Equiv.addRight v) (fun y => codeBit (codeDot x y))
  rw [two_mul]
  calc
    _ = (∑ y, codeBit (codeDot x (y + v))) + ∑ y, codeBit (codeDot x y) :=
      congrArg (· + ∑ y, codeBit (codeDot x y)) h.symm
    _ = _ := by
      rw [← sum_add_distrib]
      simp [hf, ZMod.card]

def codeEntry (e : Fin m ≃ {v : Fin n → ZMod 2 // v ≠ 0})
    (a : Fin n → ZMod 2) (j : Fin m) : ZMod 2 := codeDot a (e j).val

def codeRow (e : Fin m ≃ {v : Fin n → ZMod 2 // v ≠ 0}) (a : Fin m) :
    Finset (Fin m) := univ.filter fun j => codeEntry e (e a).val j = 1

theorem code_weight (e : Fin m ≃ {v : Fin n → ZMod 2 // v ≠ 0})
    (x : Fin n → ZMod 2) :
    (∑ j, codeBit (codeEntry e x j)) = ∑ y, codeBit (codeDot x y) := by
  let f (y : Fin n → ZMod 2) := codeBit (codeDot x y)
  have hz : f 0 = 0 := by simp [f, codeDot, codeBit]
  calc
    _ = ∑ y : {v : Fin n → ZMod 2 // v ≠ 0}, f y.val :=
      e.sum_comp (fun y => f y.val)
    _ = ∑ y ∈ univ.erase (0 : Fin n → ZMod 2), f y := by
      symm
      exact sum_subtype _ (fun y => by simp) f
    _ = _ := by
      have h := sum_erase_add univ f (mem_univ (0 : Fin n → ZMod 2))
      rw [hz, add_zero] at h
      exact h

theorem code_weight_exact (e : Fin m ≃ {v : Fin n → ZMod 2 // v ≠ 0})
    (x : Fin n → ZMod 2) (hx : x ≠ 0) {t : ℕ} (ht : 2 ^ n = 2 * t) :
    (∑ j, codeBit (codeEntry e x j)) = t := by
  rw [code_weight]
  have := code_balance x hx
  omega

theorem code_weight_le (e : Fin m ≃ {v : Fin n → ZMod 2 // v ≠ 0})
    (x : Fin n → ZMod 2) {t : ℕ} (ht : 2 ^ n = 2 * t) :
    (∑ j, codeBit (codeEntry e x j)) ≤ t := by
  by_cases hx : x = 0
  · subst x
    simp [codeEntry, codeDot, codeBit]
  · exact (code_weight_exact e x hx ht).le

theorem code_row_exact (e : Fin m ≃ {v : Fin n → ZMod 2 // v ≠ 0})
    {t : ℕ} (ht : 2 ^ n = 2 * t) (a : Fin m) :
    (codeRow e a).card = t := by
  have h := code_weight_exact e _ (e a).property ht
  simpa only [codeBit, sum_boole, Nat.cast_id, codeRow] using h

theorem code_symmetric (e : Fin m ≃ {v : Fin n → ZMod 2 // v ≠ 0})
    (a j : Fin m) : j ∈ codeRow e a ↔ a ∈ codeRow e j := by
  simp only [codeRow, mem_filter, mem_univ, true_and]
  unfold codeEntry
  rw [code_dot_swap]

theorem code_pair_exact (e : Fin m ≃ {v : Fin n → ZMod 2 // v ≠ 0})
    {t : ℕ} (ht : 2 ^ n = 2 * t) (a b : Fin m) (hne : a ≠ b) :
    2 * (codeRow e a \ codeRow e b).card = t := by
  have hx : (e a).val + (e b).val ≠ 0 := by
    intro he
    have hzero : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    apply hne
    apply e.injective
    apply Subtype.ext
    exact funext fun j => hzero _ _ (congrFun he j)
  have hs := sum_congr (s₁ := (univ : Finset (Fin m))) rfl
    (fun j _ => code_pair_bits (codeEntry e (e a).val j) (codeEntry e (e b).val j))
  have hadd (j) : codeEntry e (e a).val j + codeEntry e (e b).val j =
      codeEntry e ((e a).val + (e b).val) j := (code_dot_add _ _ _).symm
  simp only [sum_add_distrib, ← mul_sum, hadd,
    code_weight_exact e _ (e a).property ht, code_weight_exact e _ (e b).property ht,
    code_weight_exact e _ hx ht] at hs
  have hcard : (codeRow e a \ codeRow e b).card =
      ∑ j, if codeEntry e (e a).val j = 1 ∧ codeEntry e (e b).val j ≠ 1 then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext j
    simp only [codeRow, mem_sdiff, mem_filter, mem_univ, true_and, ne_eq]
  rw [hcard]
  omega

theorem code_majority (e : Fin m ≃ {v : Fin n → ZMod 2 // v ≠ 0})
    {t : ℕ} (ht : 2 ^ n = 2 * t) (a b c : Fin m) :
    t ≤ (((codeRow e a ∩ codeRow e b) ∪ (codeRow e a ∩ codeRow e c)) ∪
      (codeRow e b ∩ codeRow e c)).card := by
  let x := (e a).val
  let y := (e b).val
  let z := (e c).val
  have hs := sum_congr (s₁ := (univ : Finset (Fin m))) rfl
    (fun j _ => code_majority_bits (codeEntry e x j) (codeEntry e y j) (codeEntry e z j))
  have hadd (j) : codeEntry e x j + codeEntry e y j + codeEntry e z j =
      codeEntry e (x + y + z) j := by
    simp only [codeEntry, code_dot_add]
  simp only [sum_add_distrib, ← mul_sum, hadd,
    code_weight_exact e x (e a).property ht, code_weight_exact e y (e b).property ht,
    code_weight_exact e z (e c).property ht] at hs
  have hcard : (((codeRow e a ∩ codeRow e b) ∪ (codeRow e a ∩ codeRow e c)) ∪
      (codeRow e b ∩ codeRow e c)).card =
      ∑ j, if (codeEntry e x j = 1 ∧ codeEntry e y j = 1 ∨
        codeEntry e x j = 1 ∧ codeEntry e z j = 1) ∨
        codeEntry e y j = 1 ∧ codeEntry e z j = 1 then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext j
    simp only [codeRow, mem_union, mem_inter, mem_filter, mem_univ, true_and, x, y, z]
  rw [hcard]
  have := code_weight_le e (x + y + z) ht
  omega

theorem code_scale (N : ℕ) (hn : 1 ≤ N) :
    ∃ u : ℕ, 2*N+2 ≤ 2^(u+3) ∧ 2^(u+3) ≤ 8*N := by
  induction N, hn using Nat.le_induction with
  | base => exact ⟨0,by decide,by decide⟩
  | succ n hp ih =>
    obtain ⟨u,hu,hv⟩ := ih
    by_cases h : 2*(n+1)+2 ≤ 2^(u+3)
    · exact ⟨u,h,by omega⟩
    refine ⟨u+1,?_⟩
    rw [show u+1+3 = u+3+1 by omega,pow_succ]
    omega

/-- A symmetric array indexed by the nonzero binary vectors. The majority
estimate also holds when the sum of the three vectors vanishes. -/
theorem code_raw (N : ℕ) (hn : 1 ≤ N) :
    ∃ m t : ℕ, 2*N+1 ≤ m ∧ m ≤ 8*N ∧ 7 ≤ m ∧ m + 1 = 2 * t ∧
      ∃ S : Fin m → Finset (Fin m),
        (∀ a, (S a).card = t) ∧
        (∀ j, (univ.filter fun a => j ∈ S a).card = t) ∧
        (∀ a b, a ≠ b → 2 * (S a \ S b).card = t) ∧
        (∀ a b c, t ≤ (((S a ∩ S b) ∪ (S a ∩ S c)) ∪ (S b ∩ S c)).card) := by
  obtain ⟨u,hu,hv⟩ := code_scale N hn
  let n := u + 3
  let t := 2 ^ (u + 2)
  let m := 2 ^ n - 1
  have ht : 2 ^ n = 2 * t := by
    dsimp [n, t]
    rw [pow_succ, Nat.mul_comm]
  have hlarge : 8 ≤ 2 ^ n :=
    Nat.pow_le_pow_right (n := 2) (by decide) (show 3 ≤ n from by dsimp [n]; omega)
  change 2*N+2 ≤ 2^n at hu
  change 2^n ≤ 8*N at hv
  have he : Fintype.card (Fin m) = Fintype.card {v : Fin n → ZMod 2 // v ≠ 0} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl (fun v : Fin n → ZMod 2 => v = 0)]
    simp [ZMod.card, m]
  let e := Fintype.equivOfCardEq he
  refine ⟨m, t, by dsimp [m]; omega, by dsimp [m]; omega, by dsimp [m]; omega, by dsimp [m]; omega,
    codeRow e, code_row_exact e ht, ?_, code_pair_exact e ht, code_majority e ht⟩
  intro j
  have hsame : (univ.filter fun a => j ∈ codeRow e a) = codeRow e j := by
    ext a
    rw [mem_filter, code_symmetric, and_iff_right (mem_univ a)]
  rw [hsame, code_row_exact e ht]

end Amplify
