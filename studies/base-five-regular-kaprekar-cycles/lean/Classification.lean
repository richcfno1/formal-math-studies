import Descent

noncomputable section
namespace Kaprekar
open Finset


variable {u v : Triple} {s m n : ℕ} {i : Index}

theorem doubled.mass (p : doubled u) : Kaprekar.mass u = 2 * Kaprekar.mass (half u) := by
  simp only [Kaprekar.mass,half]
  unfold doubled at p
  omega

theorem doubled.pack (p : doubled u) (s m : ℕ) :
    packed s m u = packed s (m*2) (half u) := by
  have a : u.a = 2*(u.a/2) := by unfold doubled at p; omega
  have b : u.b = 2*(u.b/2) := by unfold doubled at p; omega
  have c : u.c = 2*(u.c/2) := by unfold doubled at p; omega
  simp only [packed,half]
  rw [mul_assoc,mul_assoc,mul_assoc,←a,←b,←c]

theorem Circuit.factorization (h : Circuit u) (s : ℕ) :
    ∃ k v, Good v ∧ packed s 1 u = packed s (2^k) v := by
  generalize e : mass u = n
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases p : mass u%2=1
    · exact ⟨0,u,h.alternative.1 p,rfl⟩
    have t : mass u%2=0 := by omega
    have d := h.alternative.2 t
    have f : 0 < mass u := by
      have := h.basic
      unfold mass
      omega
    have l := d.mass
    obtain ⟨k,v,g,z⟩ := ih (mass (half u)) (by omega) (h.down t) rfl
    refine ⟨k+1,v,g,?_⟩
    rw [pow_succ',d.pack]
    have eq : ∀ a b x y, packed s a x = packed s b y →
        packed s (a*2) x = packed s (2*b) y := by
      intro a b x y e
      rw [mul_comm a,packed,packed]
      simp only [packed,Index.mk.injEq,Nat.add_right_cancel_iff] at e
      rw [mul_assoc,mul_assoc,mul_assoc,e.2.1,e.2.2.1,e.2.2.2.2]
      simp [mul_assoc]
    exact eq 1 _ _ _ z

theorem iterate_pack (h : Good u) (hs : 0<s) (hm : 0<m) (j : ℕ) :
    F^[j] (packed s m u) = packed s m (move^[j] u) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact transition hs hm (h.iter j).1

theorem period_pack (h : Good u) (hs : 0<s) (hm : 0<m) :
    Function.minimalPeriod F (packed s m u) = Function.minimalPeriod move u := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro j
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [iterate_pack h hs hm,(packed_inj s hm).eq_iff]

theorem packed_cycle (h : Good u) (hs : 0<s) (hm : 0<m) : Reg (packed s m u) := by
  have b := (bound h).1
  refine ⟨⟨_,b,?_⟩,fun j => ?_⟩
  · rw [iterate_pack h hs hm,Function.iterate_minimalPeriod]
  rw [iterate_pack h hs hm]
  exact (h.iter j).1.regular hs hm

theorem classification (i : Index) : Reg i ↔
    ∃ s k u, 0 < s ∧ Good u ∧ i = packed s (2^k) u := by
  constructor
  · intro h
    obtain ⟨k,u,t,p⟩ := (reduced h).factorization i.d0
    exact ⟨i.d0,k,u,h.now.1,t,(repack h).symm.trans p⟩
  rintro ⟨s,k,u,p,t,rfl⟩
  exact packed_cycle t p (by positivity)

end Kaprekar
