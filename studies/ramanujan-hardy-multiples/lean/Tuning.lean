import Layers
namespace DigitsRH
noncomputable section
open Nat

variable {b t e r n u : ℕ}

theorem tune (ht : 0<t) (he : b^e ≡ 1 [MOD t]) (h : r≤e) (w l : ℕ) :
    ∃ n : ℕ, l≤n ∧ n≤l+t ∧ w+b^r*n ≡ 0 [MOD t] := by
  let a := (w+b^r*l)*b^(e-r)
  let q := a%t
  have hq : q<t := Nat.mod_lt _ ht
  refine ⟨l+(t-q),by omega,by omega,?_⟩
  have d : b^r*q ≡ w+b^r*l [MOD t] := by
    refine ((Nat.mod_modEq a t).mul_left _).trans ?_
    unfold a
    rw [mul_left_comm,←pow_add,Nat.add_sub_of_le h]
    simpa using he.mul_left (w+b^r*l)
  rw [mul_add,←add_assoc]
  refine (d.symm.add_right _).trans ?_
  rw [←mul_add,Nat.add_sub_of_le hq.le]
  exact modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)

theorem represent (hb : 1<b) (l : b*coin b ≤ n) (h : n ≤ coin b*u) :
    ∃ x y : ℕ, x ≤ u ∧ y ≤ coin b ∧ n=coin b*x+b*y := by
  have p : 0<coin b := by unfold coin;positivity
  let y := (n*b^2)%coin b
  have c : y<coin b := Nat.mod_lt _ p
  have e : b^3 ≡ 1 [MOD coin b] := by
    have f : b^3-1=coin b*(b-1) := by
      unfold coin
      rw [Nat.mul_sub,mul_one]
      have : (b^2+b+1)*b=b^3+b^2+b := by ring
      omega
    symm
    apply (Nat.modEq_iff_dvd' (by exact Nat.one_le_pow _ _ (by omega))).mpr
    rw [f]; exact dvd_mul_right _ _
  have d : b*y ≡ n [MOD coin b] := by
    refine ((Nat.mod_modEq _ _).mul_left _).trans ?_
    rw [mul_left_comm,←pow_succ']
    simpa using e.mul_left n
  have g : b*y ≤ n := (Nat.mul_le_mul_left b c.le).trans l
  obtain ⟨x,s⟩ := (Nat.modEq_iff_dvd' g).mp d
  exact ⟨x,y,le_of_mul_le_mul_left (by omega : coin b*x ≤ coin b*u) p,c.le,by omega⟩

theorem sizes (hb : 1<b) (hr : 2≤r) (h : r-1 ≡ 1 [MOD b]) (a : ℕ) :
    ∃ t u J : ℕ, t = r-1+2*J ∧ 0<t ∧ t ≡ 1 [MOD b] ∧
      a+u+coin b+1=(b-1)*J ∧ b*coin b+t ≤ coin b*u := by
  let P := b*coin b+r+a+coin b+1
  let J := b*(8*P)
  let u := (b-1)*J-(a+coin b+1)
  have l : 8*P ≤ J := Nat.le_mul_of_pos_left _ (by omega)
  have d : J ≤ (b-1)*J := Nat.le_mul_of_pos_left _ (by omega)
  have x : a+u+coin b+1=(b-1)*J := by unfold P at l; unfold u;omega
  refine ⟨r-1+2*J,u,J,rfl,by omega,?_,x,?_⟩
  · have e : 2*J ≡ 0 [MOD b] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right b _) _)
    simpa using h.add e
  have w : 7 ≤ coin b := by unfold coin;nlinarith
  have v := Nat.mul_le_mul_right u w
  unfold P at l
  omega

end
end DigitsRH
