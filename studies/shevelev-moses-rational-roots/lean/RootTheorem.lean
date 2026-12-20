import RationalZero

namespace Shevelev
noncomputable section
open Polynomial

theorem eval_P (f : ℕ → ℚ[X]) (h : Source f) (x : ℚ) :
    (∀ m : ℕ, eval x (f (2*(m+1))) = E x (m+1)) ∧
    (∀ m : ℕ, eval x (f (2*m+1)) = O x m) := by
  have a := determine h (baseChange (Int.castRingHom ℚ))
  constructor
  · intro m
    have t := a (2*m+1)
    rw [show 2*m+1+1=2*(m+1) by omega,even_eq] at t
    rw [t,eval_map]
    change eval₂RingHom (Int.castRingHom ℚ) x (E X (m+1)) = _
    unfold E
    rw [map_S,map_add,map_natCast]
    simp
  · intro m
    rw [a (2*m),odd_eq,eval_map]
    change eval₂RingHom (Int.castRingHom ℚ) x (O X m) = _
    unfold O E
    rw [map_add,map_mul,map_mul,map_ofNat,map_add,map_mul,map_ofNat,map_natCast,
        map_S,map_D,map_add,map_natCast]
    simp

def RationalZeros (n : ℕ) (x : ℚ) : Prop :=
  n=3 ∧ x= -4/3 ∨ 4 ∣ n ∧ x= -(n:ℚ)/2

theorem classification (f : ℕ → ℚ[X]) (h : Source f) (n : ℕ) (hn : 0<n) (x : ℚ) :
    eval x (f n) = 0 ↔ RationalZeros n x := by
  rcases Nat.even_or_odd' n with ⟨m,rfl|rfl⟩
  · cases m with
    | zero => omega
    | succ m =>
      rw [(eval_P f h x).1 m,E,S_roots,RationalZeros,or_iff_right (by omega),
        Nat.odd_iff]
      push_cast
      constructor
      · rintro ⟨l,u⟩
        exact ⟨by omega,by linarith⟩
      rintro ⟨l,u⟩
      exact ⟨by linarith,by omega⟩
  rw [(eval_P f h x).2 m,center,T_roots,RationalZeros,or_iff_left (by omega)]
  constructor
  · rintro ⟨rfl,hx⟩
    norm_num at hx
    exact ⟨rfl,by linarith⟩
  rintro ⟨t,rfl⟩
  obtain rfl : m=1 := by omega
  norm_num

def conjectureFour : Prop :=
  ∀ f : ℕ → ℚ[X], Source f → ∀ n : ℕ, 0<n →
    ((∃ x : ℚ, eval x (f n) = 0) ↔ n=3 ∨ 4 ∣ n) ∧
    (4 ∣ n → ∀ x : ℚ, eval x (f n) = 0 ↔ x= -(n:ℚ)/2)

theorem fourth : conjectureFour := by
  intro f h n hn
  simp_rw [classification f h n hn,RationalZeros]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨x,⟨a,_⟩|⟨a,_⟩⟩
    · exact .inl a
    exact .inr a
  · rintro (a|a)
    · exact ⟨_,.inl ⟨a,rfl⟩⟩
    exact ⟨_,.inr ⟨a,rfl⟩⟩
  · intro v x
    simp [v,show n≠3 by omega]

end
end Shevelev
