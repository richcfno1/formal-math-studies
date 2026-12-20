import Totient
import Mathlib.Data.Nat.Prime.Factorial

noncomputable section
open Finset
open scoped Classical
namespace PrimeMap

variable {x y a n k D m : ℕ}

theorem separates (u : IsPrimePow x) (v : IsPrimePow y) (h : x.minFac = y.minFac)
    (lt : x < y) : 2*x ≤ y := by
  have r := u.minFac_pow_factorization_eq
  rw [h] at r
  have s := v.minFac_pow_factorization_eq
  have w : x.factorization y.minFac < y.factorization y.minFac := by
    by_contra! e
    have t := Nat.pow_le_pow_right (Nat.minFac_pos y) e
    rw [r,s] at t
    omega
  have t := Nat.pow_le_pow_right (Nat.minFac_pos y) w
  rw [pow_succ',r,s] at t
  exact le_trans (Nat.mul_le_mul_right _ (Nat.minFac_prime v.ne_one).two_le) t

theorem exceptions (ha : y.factorial ≤ a) :
    #{i ∈ Ico (a+1) (a+1+y.factorial) | landmark i ∧ ¬ y.factorial.Coprime i} ≤ y := by
  let s := {i ∈ Ico (a+1) (a+1+y.factorial) | landmark i ∧ ¬ y.factorial.Coprime i}
  have info : ∀ i ∈ s, a < i ∧ i ≤ a+y.factorial ∧ IsPrimePow i ∧ i.minFac ≤ y := by
    intro i hi
    obtain ⟨h,hl,hc⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp h
    have h3 : i ≠ 1 := by have := Nat.factorial_pos y; omega
    have h4 := hl.resolve_left h3
    rw [Nat.coprime_comm,Nat.coprime_factorial_iff h3] at hc
    exact ⟨by omega,by omega,h4,by omega⟩
  suffices #s ≤ #(Icc 1 y) by simpa using this
  apply card_le_card_of_injOn Nat.minFac
  · intro i hi
    exact mem_Icc.mpr ⟨Nat.minFac_pos _,(info i hi).2.2.2⟩
  intro i hi j hj h
  obtain ⟨i1,i2,qi,_⟩ := info i hi
  obtain ⟨j1,j2,qj,_⟩ := info j hj
  rcases lt_trichotomy i j with t|t|t
  · have := separates qi qj h t
    omega
  · exact t
  have := separates qj qi h.symm t
  omega

theorem A_split (a m : ℕ) :
    A (a+m) = A a + #{i ∈ Ico (a+1) (a+1+m) | landmark i} := by
  unfold A
  rw [count_sum,count_sum,show a+m+1=a+1+m by omega,← sum_Ico_consecutive _
    (show 1 ≤ a+1 by omega) (show a+1 ≤ a+1+m by omega)]
  simp [sum_boole]

theorem A_add (a m : ℕ) : A (a+m) ≤ A a + m := by
  rw [A_split]
  apply Nat.add_le_add_left
  exact (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)

theorem A_mono : Monotone A := count_mono _

theorem A_block (ha : y.factorial ≤ a) :
    A (a+y.factorial) ≤ A a + (y.factorial.totient + y) := by
  rw [A_split,← card_filter_add_card_filter_not y.factorial.Coprime]
  apply Nat.add_le_add_left
  apply Nat.add_le_add
  · rw [← Nat.filter_coprime_Ico_eq_totient _ (a+1)]
    exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  rw [filter_filter]
  exact exceptions ha

theorem A_many (ha : y.factorial ≤ a) (hd : D*(y.factorial.totient+y) ≤ y.factorial)
    (m : ℕ) : D*A (a+m*y.factorial) ≤ D*A a + m*y.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,← add_assoc]
    have t := Nat.mul_le_mul_left D (A_block (show y.factorial ≤ a+m*y.factorial by omega))
    rw [mul_add] at t
    omega

theorem A_local (h : k ≤ n) (hd : 0 < D) :
    D*A n ≤ D*A k + (n-k) + (D+1)*(2^(4*D)).factorial := by
  let y := 2^(4*D)
  let m := y.factorial
  let r := (n-k)/m
  have hr : r*m ≤ n-k := Nat.div_mul_le_self (n-k) m
  have u : n ≤ k+m+r*m := by
    have v := Nat.mod_lt (n-k) (show 0 < m from Nat.factorial_pos _)
    have z : (n-k)%m + r*m = n-k := Nat.mod_add_div' _ _
    omega
  have v : D*A (k+m+r*m) ≤ D*A (k+m)+r*m := A_many
    (show y.factorial ≤ k+m from Nat.le_add_left _ _) (spare hd) r
  have a := Nat.mul_le_mul_left D (A_mono u)
  have b := Nat.mul_le_mul_left D (A_add k m)
  rw [mul_add] at b
  change D*A n ≤ D*A k + (n-k)+(D+1)*m
  rw [add_mul,one_mul]
  omega

end PrimeMap
