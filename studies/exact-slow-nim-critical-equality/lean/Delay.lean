import Truncate

namespace Critical
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

def witness (i : Fin 14) : ℕ := if i.val<4 then 5 else if i.val<11 then 7 else 10
def team (j : ℕ) : Pick 14 :=
  univ.filter fun i => i.val<4 ∨ 11≤i.val ∨ i.val=4+2*j ∨ i.val=5+2*j
def reserve : Pick 14 := univ.filter fun i => 4≤i.val ∧ i.val<13

variable {X : Pos n} {k m : ℕ} {D : Pick n}

theorem witness_size : weight witness=99 := by decide +kernel
theorem witness_cap : ∀ i, witness i ≤ 10 := by decide +kernel
theorem teams : (team 0).card=9 ∧ (team 1).card=9 ∧ (team 2).card=9 ∧ reserve.card=9 :=
  by decide +kernel

theorem enough (p : 0<k) (e : D.card=k) (h : ∀ i∈D, m≤X i) : m≤R k X := by
  induction m generalizing X with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have g : Legal k X D := ⟨p,e,fun i t => Nat.lt_of_lt_of_le (by omega) (h i t)⟩
    obtain ⟨A,_,r⟩ := optimal (k:=k) (X:=X) ⟨D,mem_plays.mpr g⟩
    rw [r]
    apply Nat.succ_le_succ
    apply ih
    intro i t
    have := h i t
    unfold after
    split <;> omega

theorem round_reply (h : R k X%2=0) (m : Legal k X D) :
    ∃ A, R k (after (after X D) A)%2=0 ∧ R k (after (after X D) A)+2≤R k X := by
  have u := odd_child h m
  obtain ⟨A,_,q⟩ := optimal_of_pos (show 0<R k (after X D) by omega)
  exact ⟨A,by omega,by omega⟩

def round (X : Pos 14) (j : ℕ) (A : Pick 14) := after (after X (team j)) A
theorem paid (X : Pos 14) (i : Fin 14) (j : ℕ) (A : Pick 14) :
    X i ≤ round X j A i + 1 + (if i∈team j then 1 else 0) := by
  unfold round after
  split_ifs <;> omega

theorem play1 (A : Pick 14) : Legal 9 (round witness 0 A) (team 1) := by
  refine ⟨by decide,teams.2.1,fun i _ => ?_⟩
  have := paid witness i 0 A
  unfold witness at *
  split_ifs at * <;> omega
theorem play2 (A B : Pick 14) : Legal 9 (round (round witness 0 A) 1 B) (team 2) := by
  refine ⟨by decide,teams.2.2.1,fun i _ => ?_⟩
  have u := paid witness i 0 A
  have v := paid (round witness 0 A) i 1 B
  have h : 5 ≤ witness i := by unfold witness; split_ifs <;> omega
  split_ifs at u v <;> omega

theorem delayed (h : R 9 witness%2=0) : 10 ≤ R 9 witness := by
  have m : Legal 9 witness (team 0) := by
    refine ⟨by decide,teams.1,fun i _ => ?_⟩
    unfold witness
    split_ifs <;> decide
  obtain ⟨A,f,g⟩ := round_reply h m
  obtain ⟨B,u,v⟩ := round_reply f (play1 A)
  obtain ⟨C,t,r⟩ := round_reply u (play2 A B)
  have l : 3 ≤ R 9 (round (round (round witness 0 A) 1 B) 2 C) := by
    apply enough (by decide) teams.2.2.2
    intro i mi
    have a := paid witness i 0 A
    have b := paid (round witness 0 A) i 1 B
    have c := paid (round (round witness 0 A) 1 B) i 2 C
    have d : (if i∈team 0 then 1 else 0)+(if i∈team 1 then 1 else 0)+
        (if i∈team 2 then 1 else 0)+6 ≤ witness i := by
      simp only [team,reserve,mem_filter,mem_univ,true_and] at mi ⊢
      unfold witness
      split_ifs <;> omega
    omega
  unfold round at l
  omega

end
end Critical
