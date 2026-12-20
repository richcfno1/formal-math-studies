import Kimberling
import Mathlib.Data.Nat.Prime.Infinite

namespace Para

def C (x y : ℕ) := x=0 ∨ x.Coprime y

theorem c_rich : Rich C := by
  intro x k
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (x+k+1)
  refine ⟨p,by omega,?_⟩
  by_cases h : x=0
  · exact Or.inl h
  · right
    rw [Nat.coprime_comm,prime.coprime_iff_not_dvd]
    exact fun e => by have := Nat.le_of_dvd (by omega : 0 < x) e;omega

theorem c_iff (r : ℕ → ℕ) : Run C r ↔ Run Nat.Coprime r := by
  constructor
  · intro h
    refine ⟨h.start,h.pos,h.injective,fun {i} hi => ?_,fun hi hv he => h.least hi hv (Or.inr he)⟩
    exact (h.edge hi).resolve_left (Nat.ne_of_gt (h.pos _))
  · intro h
    refine ⟨h.start,h.pos,h.injective,fun hi => Or.inr (h.edge hi),?_⟩
    intro i v hi hv he
    exact h.least hi hv (he.resolve_left (Nat.ne_of_gt (h.pos _)))

theorem coprime_reserve {m : ℕ} (hm : 0 < m) :
    ∃ M, m ≤ M ∧ Reserve Nat.Coprime m M := by
  apply unbounded_reserve hm
  intro B
  obtain ⟨p,hb,hp⟩ := Nat.exists_infinite_primes (B+m+1)
  refine ⟨p,by omega,hp.pos,hp.coprime_iff_not_dvd.mpr ?_,?_⟩
  · exact fun e => by have := Nat.le_of_dvd hm e;omega
  · intro x y h
    by_cases a : p ∣ x
    · left
      rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
      intro b
      exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd a b)
    · exact Or.inr (Or.inl (Nat.coprime_comm.mpr (hp.coprime_iff_not_dvd.mpr a)))

theorem example21 : (∃! r, Run Nat.Coprime r) ∧ ∀ r, Run Nat.Coprime r →
    ∀ m : ℕ, 0 < m → ∃ k, left r k=m ∨ right r k=m := by
  constructor
  · simp only [← c_iff]
    exact well_defined c_rich
  · intro r hr m hm
    obtain ⟨M,hb,h⟩ := coprime_reserve hm
    obtain ⟨i,_,e⟩ := hr.cover hm hb h
    obtain ⟨k,_,d⟩ := index_side r i
    exact ⟨k,d.imp (fun u => u.symm.trans e) (fun u => u.symm.trans e)⟩

end Para
