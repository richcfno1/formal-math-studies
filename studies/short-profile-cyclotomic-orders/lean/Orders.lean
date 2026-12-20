import Second

noncomputable section
namespace Profile
open Polynomial Finset


theorem E_degree : E.natDegree=2 := by
  rw [E,natDegree_add_eq_right_of_natDegree_lt,natDegree_X_pow]
  refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
  simp

theorem E_ne : E≠0 := by
  intro h
  have := E_degree
  simp [h] at this

def ExactOrder (R p : Poly) (j : ℕ) := R^j∣p ∧ ¬R^(j+1)∣p

theorem extract {p a : Poly} {j : ℕ} (ha : a≠0) (hdeg : a.natDegree<2)
    (h : E^(j+1)∣p-a*E^j) : ExactOrder E p j := by
  have he : E^j∣p-a*E^j := (pow_dvd_pow E (by omega : j≤j+1)).trans h
  have hp := dvd_add he (dvd_mul_left (E^j) a)
  rw [sub_add_cancel] at hp
  refine ⟨hp,fun h' => ?_⟩
  have hd := dvd_sub h' h
  rw [sub_sub_cancel,pow_succ',mul_dvd_mul_iff_right (pow_ne_zero _ E_ne)] at hd
  have := natDegree_le_of_dvd hd ha
  rw [E_degree] at this;omega

theorem class0 (k : ℕ) : E∣P (3*k)-(B k:Poly) := by
  have he := (dvd_pow_self E (by decide : 2≠0)).trans (zero_class k)
  have hd : E∣(D k:Poly)*(1-X^3) := by
    exact ⟨(D k:Poly)*(1-X),by rw [E];ring⟩
  convert dvd_add he hd using 1
  ring

theorem exact0 (k : ℕ) : ExactOrder E (P (3*k)) 0 := by
  apply extract (a:=(B k:Poly))
  · exact_mod_cast B_ne k
  · simp
  simpa using class0 k

theorem exact1 (k : ℕ) : ExactOrder E (P (3*k+1)) 1 := by
  apply extract (a:=(F k:Poly))
  · exact_mod_cast F_ne k
  · simp
  simpa using field_one k

theorem exact2 (k : ℕ) : ExactOrder E (P (3*k+2)) 2 := by
  apply extract (a:= -(G k:Poly)*X)
  · exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast G_ne k)) X_ne_zero
  · exact lt_of_le_of_lt natDegree_mul_le (by simp)
  exact lifted_value k

theorem three_exact (n : ℕ) : ExactOrder E (P n) (n%3) := by
  rcases show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega with h|h|h
  · rw [h];convert exact0 (n/3) using 2;omega
  · rw [h];convert exact1 (n/3) using 2;omega
  rw [h];convert exact2 (n/3) using 2;omega

theorem printed_zero (k : ℕ) (hk : 1≤k) :
    E^2∣P (3*k)-(-2:Poly)^(k-1)*(3*(1-X^3)*(Nat.choose (k+1) 2:Poly)-2) := by
  cases k with
  | zero => omega
  | succ k =>
    convert zero_class (k+1) using 1
    rw [D,B_next,B,Nat.succ_sub_one]
    push_cast
    ring

theorem printed_one (k : ℕ) :
    E^2∣P (3*k+1)-E*(∑ j ∈ range (k+1), (3*(j:Poly)+1)*(-2:Poly)^j) := by
  convert field_one k using 1
  unfold F B
  push_cast
  ring

end Profile
