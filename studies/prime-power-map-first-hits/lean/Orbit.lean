import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

noncomputable section
open scoped Classical
namespace PrimeMap

def landmark (n : ℕ) : Prop := n = 1 ∨ IsPrimePow n
def q (n : ℕ) := Nat.findGreatest landmark n
def P (n : ℕ) := if n=1 then 1 else if IsPrimePow n then n / n.minFac else n - q n

variable {n p i j : ℕ}

theorem q_le (n : ℕ) : q n ≤ n := Nat.findGreatest_le n

theorem q_landmark (hn : 0 < n) : landmark (q n) :=
  Nat.findGreatest_spec hn (Or.inl rfl)

theorem q_ge (hn : 0 < n) : 1 ≤ q n := Nat.le_findGreatest hn (Or.inl rfl)
theorem q_ge_two (hn : 2 ≤ n) : 2 ≤ q n :=
  Nat.le_findGreatest hn (Or.inr Nat.prime_two.isPrimePow)

theorem above (hi : q n < i) (h : i ≤ n) : ¬landmark i := Nat.findGreatest_is_greatest hi h

theorem P_one : P 1 = 1 := ite_eq_left rfl

theorem P_power (hp : p.Prime) (hi : 0 < i) : P (p^i) = p^i/p := by
  have e := hp.isPrimePow.pow hi.ne'
  rw [P,ite_eq_right e.ne_one,ite_eq_left e,hp.pow_minFac hi.ne']

theorem P_sub (h : ¬landmark n) : P n = n - q n := by
  rw [P,ite_eq_right (fun e => h (.inl e)),ite_eq_right (fun e => h (.inr e))]

theorem P_bounds (hn : 0 < n) (h : ¬landmark n) : 0 < P n ∧ P n < n := by
  have : q n < n := lt_of_le_of_ne (q_le _) (fun e => h (e ▸ q_landmark hn))
  rw [P_sub h]
  exact ⟨Nat.sub_pos_of_lt this,Nat.sub_lt hn (q_ge hn)⟩

theorem reaches (hn : 0 < n) : ∃ i, landmark (P^[i] n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : landmark n
    · exact ⟨0,h⟩
    obtain ⟨u,v⟩ := P_bounds hn h
    obtain ⟨i,hi⟩ := ih _ v u
    exact ⟨i+1,by rw [Function.iterate_succ_apply]; exact hi⟩

/-- S is one-based, as is the orbit in the article. -/
def S (n : ℕ) := if h : 0 < n then Nat.find (reaches h) + 1 else 0
def W (n : ℕ) := P^[S n - 1] n

theorem S_pos (hn : 0 < n) : 1 ≤ S n := by rw [S,dite_eq_left hn]; omega

theorem W_landmark (hn : 0 < n) : landmark (W n) := by
  rw [W,S,dite_eq_left hn,Nat.add_sub_cancel]
  exact Nat.find_spec (reaches hn)

theorem earliest (hn : 0 < n) (hi : landmark (P^[i] n)) : S n ≤ i+1 := by
  rw [S,dite_eq_left hn]
  exact Nat.succ_le_succ (Nat.find_min' (reaches hn) hi)

theorem W_fix (h : landmark n) : W n = n := by
  have hn : 0 < n := h.elim (fun e => by omega) IsPrimePow.pos
  have t : S n ≤ 0+1 := earliest hn h
  rw [W,show S n-1=0 by omega,Function.iterate_zero_apply]

theorem W_step (hn : 0 < n) (h : ¬landmark n) : W n = W (P n) := by
  have p := (P_bounds hn h).1
  have a := S_pos hn
  have b := S_pos p
  have d := W_landmark hn
  unfold W at d
  have c : 2 ≤ S n := by
    by_contra! c
    rw [show S n-1=0 by omega,Function.iterate_zero_apply] at d
    exact h d
  rw [show S n-1=(S n-2)+1 by omega,Function.iterate_succ_apply] at d
  have s := earliest p d
  have t : S n ≤ S (P n)-1+1+1 := earliest hn (by
    rw [Function.iterate_succ_apply]
    exact W_landmark p)
  rw [W,W,show S n-1=S (P n)-1+1 by omega,Function.iterate_succ_apply]

theorem W_copy (h : landmark p) (hi : 0 < i) (gap : ∀ j, p < j → j ≤ p+i → ¬landmark j) :
    W (p+i) = W i := by
  have t : q (p+i) = p := by
    refine le_antisymm ?_ (Nat.le_findGreatest (by omega) h)
    by_contra! u
    exact gap _ u (q_le _) (q_landmark (by omega))
  have u := gap (p+i) (by omega) (le_refl _)
  rw [W_step (by omega) u,P_sub u,t,Nat.add_sub_cancel_left]

theorem visits_iff (hn : 0 < n) : (∃ i, IsPrimePow (P^[i] n)) ↔ 2 ≤ W n := by
  constructor
  · rintro ⟨i,hi⟩
    have e := earliest hn (Or.inr hi)
    rcases W_landmark hn with u|u
    · have r : P^[i] n = 1 := by
        rw [show i=i-(S n-1)+(S n-1) by omega,Function.iterate_add_apply,← W,u]
        exact Function.iterate_fixed P_one _
      exact False.elim (hi.ne_one r)
    exact u.two_le
  intro h
  refine ⟨S n - 1,?_⟩
  change IsPrimePow (W n)
  exact (W_landmark hn).resolve_left (by omega)

end PrimeMap
