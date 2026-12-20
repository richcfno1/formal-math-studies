import Alternating

noncomputable section
namespace Profile
open Polynomial Finset


theorem first_order (k : ℕ) :
    A (3*k)=B k+D k*(1-q^3) ∧ A (3*k+1)=F k*e ∧ A (3*k+2)=0 := by
  induction k with
  | zero =>
    have hb : B 0=1 := rfl
    have hd : D 0=0 := rfl
    have hf : F 0=1 := by decide
    have h1 := cube_H1 0
    have h2 := cube_H2 0
    norm_num at h1 h2
    norm_num [A,start,one,two,hb,hd,hf,map_mul,h1,h2]
    linear_combination -2*q*e2
  | succ k ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    have he : A (3*(k+1))=B (k+1)+D (k+1)*(1-q^3) := by
      rw [Nat.mul_succ,A_step,h2,h0,D_next,B_next,← Nat.mul_succ,cube_H0]
      push_cast
      linear_combination (3*((k:ModE)+1)*D k)*d2
    have hj : A (3*(k+1)+1)=F (k+1)*e := by
      have hh := A_step (3*k+1)
      rw [show 3*k+1+3=3*(k+1)+1 by omega,show 3*k+1+2=3*(k+1) by omega] at hh
      rw [hh,he,h1,cube_H1,F_next]
      push_cast
      linear_combination -(3*((k:ModE)+1)+1)*(D (k+1))*de -
        (3*((k:ModE)+1)+1)*F k*e2
    refine ⟨he,hj,?_⟩
    have hh := A_step (3*k+2)
    rw [show 3*k+2+3=3*(k+1)+2 by omega,show 3*k+2+2=3*(k+1)+1 by omega] at hh
    rw [hh,hj,h2,cube_H2]
    push_cast
    linear_combination -(3*((k:ModE)+1)+2)*q*F (k+1)*e2

theorem zero_class (k : ℕ) :
    E^2∣P (3*k)-((B k:Poly)+(D k:Poly)*(1-X^3)) := by
  apply E_eq.mp
  rw [map_add,map_mul,map_sub,map_pow,map_one,map_intCast,map_intCast]
  exact (first_order k).1

theorem field_one (k : ℕ) : E^2∣P (3*k+1)-(F k:Poly)*E := by
  apply E_eq.mp
  rw [map_mul,map_intCast];exact (first_order k).2.1

theorem field_two (k : ℕ) : E^2∣P (3*k+2) :=
  E_zero.mp (first_order k).2.2

theorem product_lift {p r s t : Poly} (h : E^2∣p-r*E) (g : E^2∣s-t*E) :
    E^3∣p*s-r*t*E^2 := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  rw [sub_eq_iff_eq_add.mp ha,sub_eq_iff_eq_add.mp hb]
  exact ⟨E*a*b+a*t+b*r,by ring⟩

theorem lifted_H2 (k : ℕ) :
    E^2∣H (3*k+2)- (-(3*(k:Poly)+2)*X)*E := by
  apply E_eq.mp
  rw [cube_H2,map_mul,map_mul,map_neg,map_add,map_mul,map_ofNat,map_ofNat,map_natCast]
  rfl

theorem lifted_value (k : ℕ) :
    E^3∣P (3*k+2)- (-(G k:Poly)*X)*E^2 := by
  induction k with
  | zero =>
    have hh := product_lift (lifted_H2 0) (field_one 0)
    have hf : F 0=1 := by decide
    have hg : G 0=2 := by decide
    norm_num [two,one,hf,hg] at hh ⊢
    exact hh
  | succ k ih =>
    have hd : E^2∣P (3*(k+1)+1)-P (3*k+2)-(F (k+1):Poly)*E := by
      rw [sub_right_comm]
      exact dvd_sub (field_one (k+1)) (field_two k)
    have hh := dvd_add (product_lift (lifted_H2 (k+1)) hd) ih
    convert hh using 1
    rw [show 3*(k+1)+2=3*k+2+3 by omega,step (3*k+2),G_next,
      show 3*k+2+2=3*(k+1)+1 by omega,show 3*k+2+3=3*(k+1)+2 by omega]
    push_cast
    ring

end Profile
