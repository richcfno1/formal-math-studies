import Multiplicative
import Additive

namespace DigitsRH
noncomputable section
open Nat

def contains (b n : ℕ) (L : List ℕ) : Prop :=
  ∃ A B : List ℕ, digits b n = A ++ L.reverse ++ B

variable {b N : ℕ}

theorem prescribed (hb : 1<b) (hN : 0<N) {L : List ℕ} (hL : Valid b L) (q : ℕ) :
    (∃ a : ℕ, 0<a ∧ q<N*a ∧ ARH b (N*a) ∧ contains b (N*a) L) ∧
    (∃ a : ℕ, 0<a ∧ q<N*a ∧ MRH b (N*a) ∧ Niven b (N*a) ∧ contains b (N*a) L) := by
  have hz := ofDigits_lt_base_pow_length hb hL.rev
  have hp : 0<N*(q+1) := by positivity
  have aux (n : ℕ) (hn : 0<n) (d : N*(q+1) ∣ n) : ∃ a : ℕ, 0<a ∧ q<n ∧ n=N*a := by
    obtain ⟨j,rfl⟩ := d
    have t := Nat.pos_of_mul_pos_left hn
    refine ⟨(q+1)*j,by positivity,?_,mul_assoc _ _ _⟩
    exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self q)
      (Nat.le_mul_of_pos_left _ hN)) (Nat.le_mul_of_pos_right _ t)
  constructor
  · obtain ⟨n,d,s,v⟩ := additive hb hp hz
    obtain ⟨a,u,g,rfl⟩ := aux n v.1 d
    exact ⟨a,u,g,v,s.word hb hL.rev rfl rfl⟩
  obtain ⟨n,d,s,v,w⟩ := multiplicative hb hp hz
  obtain ⟨a,u,g,rfl⟩ := aux n v.1 d
  exact ⟨a,u,g,v,w,s.word hb hL.rev rfl rfl⟩

theorem questionOne (hb : 1<b) (hN : 0<N) :
    (∃ a : ℕ, 0<a ∧ ARH b (N*a)) ∧
    (∃ a : ℕ, 0<a ∧ MRH b (N*a)) ∧
    (∃ a : ℕ, 0<a ∧ Niven b (N*a)) := by
  obtain ⟨⟨a,u,_,p,_⟩,⟨c,v,_,r,s,_⟩⟩ := prescribed hb hN (L:=[]) (by simp [Valid]) 0
  exact ⟨⟨a,u,p⟩,⟨c,v,r⟩,⟨c,v,s⟩⟩

theorem signed {a : ℤ} (_ha : a ≠ 0) {P : ℕ → Prop}
    (h : ∃ n : ℕ, 0<n ∧ P (a.natAbs*n)) :
    ∃ m : ℤ, ∃ n : ℕ, a*m=n ∧ P n := by
  obtain ⟨n,_,p⟩ := h
  by_cases e : 0≤a
  · exact ⟨n,_,by push_cast;rw [abs_of_nonneg e],p⟩
  exact ⟨-(n:ℤ),_,by push_cast;rw [abs_of_neg (by omega : a<0)];ring,p⟩

theorem allIntegers (hb : 1<b) (a : ℤ) :
    ((∃ m : ℤ, ∃ n : ℕ, a*m=n ∧ ARH b n) ∧
     (∃ m : ℤ, ∃ n : ℕ, a*m=n ∧ MRH b n) ∧
     (∃ m : ℤ, ∃ n : ℕ, a*m=n ∧ Niven b n)) ↔ a≠0 := by
  constructor
  · rintro ⟨⟨m,n,h,p⟩,_⟩ rfl
    have := p.1
    simp at h;omega
  intro ha
  obtain ⟨u,v,w⟩ := questionOne hb (Int.natAbs_pos.mpr ha)
  exact ⟨signed ha u,signed ha v,signed ha w⟩

end
end DigitsRH
