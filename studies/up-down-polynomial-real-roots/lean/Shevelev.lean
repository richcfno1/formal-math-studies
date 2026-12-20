import Splitting

noncomputable section
namespace Up
open Polynomial Finset

theorem unique {k : ℕ} {P Q : ℝ[X]} (h : IsUp k P) (g : IsUp k Q) : P = Q := by
  let f (n : ℕ) : ℝ := ((n+k+1 : ℕ) : ℝ)
  have e : Function.Injective f := by
    intro m n he
    exact Nat.add_right_cancel (Nat.add_right_cancel (Nat.cast_injective he))
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective e).mono
  rintro x ⟨n,rfl⟩
  have l : k < 2^(n+k+1-1) := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  exact (h _ (by omega) l).trans (g _ (by omega) l).symm

theorem index_classification {r d : ℕ} {P : ℝ[X]} (h : IsUp (index r d) P) :
    P.Splits ↔ d ≤ 1 ∨ d = 2 ∧ 3 ≤ r := by
  rw [unique h (family _ _),classification]

theorem quadratic (r : ℕ) : core r 2 =
    (X - C ((r : ℝ)+3)) * (X^2 - C (r : ℝ)*X + C 2) := by
  norm_num [core,height,tail,Nat.factorial,prod_range_succ,map_ofNat]
  ring

theorem simultaneous (r : ℕ) (hr : 4 ≤ r) :
    0 < index r 2 ∧ TwoZeros (index r 2) ∧ IsUp (index r 2) (poly r 2) ∧
    (poly r 2).Splits ∧ ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ r-1 < y ∧ y < r ∧
      Irrational x ∧ Irrational y ∧ (poly r 2).eval x = 0 ∧ (poly r 2).eval y = 0 := by
  obtain ⟨x,y,a,b,c,e,f,u,v⟩ := large (r := r) (d := 2)
    (by decide) (by decide) (by omega) (by omega)
  exact ⟨lt_of_lt_of_le (by positivity) (size _ _).1,
    (holes _ _).mpr le_rfl,family _ _,(classification _ _).mpr (by omega),
    x,y,a,b,c,e,u,v,(root_iff _ _ _).mpr (Or.inr ((f _).mpr (Or.inl rfl))),
    (root_iff _ _ _).mpr (Or.inr ((f _).mpr (Or.inr (Or.inl rfl))))⟩

theorem unbounded (B : ℕ) :
    ∃ k : ℕ, B < k ∧ TwoZeros k ∧ ∃ P, IsUp k P ∧ P.Splits ∧
      ∃ x : ℝ, Irrational x ∧ P.eval x = 0 := by
  obtain ⟨_,b,c,e,x,_,_,_,_,_,u,_,f,_⟩ := simultaneous (B+4) (by omega)
  have l : B < 2^(B+4+2) := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  exact ⟨_,lt_of_lt_of_le l (size _ _).1,b,_,c,e,x,u,f⟩

theorem conjecture_one : ¬First := by
  intro h
  obtain ⟨k,_,_,P,c,_,x,u,e⟩ := unbounded 0
  obtain ⟨q,w⟩ := h k P c x e
  exact u ⟨q,w.symm⟩

theorem conjecture_two : ¬Second := by
  intro h
  obtain ⟨k,l,b,P,c,e,_⟩ := unbounded 0
  exact (h k P l c).mp e b
end Up
