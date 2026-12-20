import Odd

namespace Shevelev
noncomputable section
open Polynomial

def Top (f : ℤ[X]) (n : ℕ) (a : ℤ) := f.natDegree ≤ n ∧ f.coeff n = a

theorem Top.linear {f : ℤ[X]} {n : ℕ} {a : ℤ} (h : Top f n a) (c : ℤ) :
    Top (f*(X+C c)) (n+1) a := by
  constructor
  · exact natDegree_mul_le.trans (Nat.add_le_add h.1 (natDegree_X_add_C _).le)
  rw [mul_add,coeff_add,coeff_mul_X,h.2,coeff_mul_C,coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt h.1 (by omega : n<n+1))]
  ring

theorem topD (n : ℕ) : Top (D X n) n 1 := by
  induction n with
  | zero => simp [D,Top]
  | succ n ih =>
    rw [D,show (X : ℤ[X])-↑n-1=X+C (-(n:ℤ)-1) by simp; ring]
    exact ih.linear _

theorem topF (n : ℕ) : Top (F (n+1)) n (n+1) := by
  unfold F
  induction n with
  | zero => simp [S,D,Top]
  | succ n ih =>
    rw [S.eq_2 X X (n+1),← C_eq_natCast]
    have l := ih.linear ((n+1:ℕ):ℤ)
    have u := topD (n+1)
    exact ⟨natDegree_add_le_of_degree_le u.1 l.1,by
      rw [coeff_add,u.2,l.2]; push_cast; ring⟩

theorem topO (n : ℕ) :
    Top (2*(X+(n:ℤ[X]))*F n + D X n) n (2*n+1) := by
  cases n with
  | zero => simp [F,D,S,Top]
  | succ n =>
    have l := (topF n).linear ((n+1:ℕ):ℤ)
    have u := topD (n+1)
    rw [show 2*(X+↑(n+1:ℕ))*F (n+1)=C 2 * (F (n+1)*(X+C ((n+1:ℕ):ℤ))) by simp; ring]
    refine ⟨natDegree_add_le_of_degree_le (natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact l.1)) u.1,?_⟩
    rw [coeff_add,coeff_C_mul,l.2,u.2]
    push_cast
    ring

theorem capF (n : ℕ) : mass (F n) ∣ n := by
  cases n with
  | zero => simp
  | succ n =>
    have t := (mass_iff _ _).mp (dvd_refl (mass (F (n+1)))) n
    rw [(topF n).2] at t
    exact_mod_cast t

end
end Shevelev
