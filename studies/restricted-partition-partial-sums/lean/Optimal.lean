import Spacing
open Finset
namespace PartialSums

variable {d n m b p : ℕ} {Q : Finset ℕ}

theorem Schedule.bound {n : ℕ} (hs : Schedule d n Q) : n ≤ 1 + d * Q.card := by
  induction n using Nat.strong_induction_on generalizing Q with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨j,hj,hlt,hg⟩ := hs.2 n hn le_rfl
      have cut : Schedule d j (Q.erase n) := by
        constructor
        · intro h
          exact mem_erase.mpr ⟨by omega,(mem_insert.mp hj).resolve_left (by omega)⟩
        · intro k hk hkj
          obtain ⟨u,hu,huk,hgk⟩ := hs.2 k hk (by omega)
          refine ⟨u,?_,huk,hgk⟩
          simp only [mem_insert,mem_erase]
          rcases mem_insert.mp hu with hu|hu
          · exact Or.inl hu
          · exact Or.inr ⟨by omega,hu⟩
      have hl := ih j hlt cut
      have he : (Q.erase n).card+1 = Q.card := card_erase_add_one (hs.1 hn)
      rw [← he,mul_add,mul_one]
      omega
    · omega

theorem design (d : ℕ) (h : n ≤ 1+d*m) :
    ∃ Q : Finset ℕ, Q.card ≤ m ∧ Schedule d n Q := by
  induction m generalizing n with
  | zero =>
    simp only [mul_zero] at h
    exact ⟨∅,by simp,fun _ => by omega, fun j _ _ => by omega⟩
  | succ m ih =>
    rw [Nat.mul_succ] at h
    by_cases hn : 2 ≤ n
    · let t := max 1 (n-d)
      obtain ⟨Q,hq,hs⟩ := ih (n:=t) (by unfold t; omega)
      refine ⟨insert n Q, (card_insert_le _ _).trans (by omega), fun _ => mem_insert_self _ _,?_⟩
      intro j hj hjn
      by_cases hle : j ≤ t
      · obtain ⟨i,hi,hij,hg⟩ := hs.2 j hj hle
        refine ⟨i,?_,hij,hg⟩
        simp only [mem_insert] at hi ⊢
        exact hi.imp_right Or.inr
      · refine ⟨t,?_,by omega,by unfold t; omega⟩
        by_cases ht : t = 1
        · rw [ht]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem (hs.1 (by unfold t at *; omega)))
    · exact ⟨∅,by simp,fun _ => by omega, fun j _ _ => by omega⟩

theorem optimal (hp : p.Prime) (hb : p ≤ b)
    (h1 : (d+1)*(p-1) < b) (h2 : b ≤ (d+2)*(p-1)) :
    (∃ Q : Finset ℕ, Q.card ≤ m ∧ Detects b p n Q) ↔ n ≤ 1 + d*m := by
  refine ⟨?_,?_⟩
  · rintro ⟨Q,hq,hd⟩
    exact (needSpacing hp hb h1 h2 hd).bound.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left d hq) _)
  · intro h
    obtain ⟨Q,hq,hs⟩ := design d h
    exact ⟨Q,hq,sufficesSchedule hp hb h1 hs⟩

theorem binaryBudget (hb : 2 ≤ b) :
    (∃ Q : Finset ℕ, Q.card ≤ m ∧ Detects b 2 n Q) ↔ n ≤ 1+(b-2)*m := by
  exact optimal Nat.prime_two hb (by simp; omega) (by simp; omega)

end PartialSums
