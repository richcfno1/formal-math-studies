import Center

namespace Shevelev
noncomputable section
open Polynomial Finset

theorem scaled (f : ℤ[X]) (m : ℕ) (d : f.natDegree ≤ m) (r : ℚ)
    (h : eval₂ (Int.castRingHom ℚ) r f = 0) :
    ∑ i ∈ range (m+1), f.coeff i*r.num^i*(r.den:ℤ)^(m-i) = 0 := by
  rw [← eval_map,eval_eq_sum_range' (n:=m+1) (natDegree_map_le.trans d |>.trans_lt
    (Nat.lt_succ_self _))] at h
  suffices ((∑ i ∈ range (m+1), f.coeff i*r.num^i*(r.den:ℤ)^(m-i) : ℤ) : ℚ) = 0 by
    exact_mod_cast this
  rw [← mul_zero ((r.den:ℚ)^m),← h,Finset.mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  have e := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [coeff_map,Int.coe_castRingHom]
  push_cast
  rw [← r.mul_den_eq_num,mul_pow,show (r.den:ℚ)^m =
     (r.den:ℚ)^i*(r.den:ℚ)^(m-i) by rw [← pow_add,Nat.add_sub_of_le e]]
  ring

theorem last_two (f : ℤ[X]) (m : ℕ) (d : f.natDegree ≤ m+1) (r : ℚ)
    (h : eval₂ (Int.castRingHom ℚ) r f = 0) :
    (mass f:ℤ)*r.den^2 ∣
      f.coeff (m+1)*r.num^(m+1)+f.coeff m*r.num^m*r.den := by
  have t := scaled f (m+1) d r h
  rw [sum_range_succ,sum_range_succ,Nat.sub_self,pow_zero,mul_one,
    show m+1-m=1 by omega,pow_one] at t
  have u := (mass_iff f _).mp dvd_rfl
  rw [show f.coeff (m+1)*r.num^(m+1)+f.coeff m*r.num^m*r.den =
      -(∑ i ∈ range m, f.coeff i*r.num^i*(r.den:ℤ)^(m+1-i)) by linear_combination t,
      dvd_neg]
  apply Finset.dvd_sum
  intro i hi
  exact mul_dvd_mul (dvd_mul_of_dvd_left (u i) _) (pow_dvd_pow _ (by
    have := mem_range.mp hi
    omega))

theorem cancel_num {b c : ℕ} {a : ℤ} (h : b.Coprime a.natAbs)
    (u : (b:ℤ) ∣ (c:ℤ)*a) : b ∣ c := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast] at u
  exact h.dvd_of_dvd_mul_right u

theorem den_lift (a : ℤ) (b c d : ℕ) (z t : ℤ) (u : b.Coprime a.natAbs)
    (hc : c≠0) (hb : 0<b) (hd : Squarefree d) (k : (c:ℤ) ∣ z)
    (e : 6*z=(c:ℤ)*d*t)
    (f : (c:ℤ)*b^2 ∣ (c:ℤ)*d*a + z*b) :
    b ∣ d ∧ b ∣ 6 := by
  obtain ⟨v,hv⟩ := k
  rw [hv,show (c:ℤ)*d*a+c*v*b=(c:ℤ)*(d*a+v*b) by ring,
    mul_dvd_mul_iff_left (by exact_mod_cast hc : (c:ℤ)≠0)] at f
  rw [hv,show 6*((c:ℤ)*v)=(c:ℤ)*(6*v) by ring,mul_assoc,
    mul_right_inj' (by exact_mod_cast hc : (c:ℤ)≠0)] at e
  have w : b ∣ d := cancel_num u ((dvd_add_left (dvd_mul_left _ _)).mp
    ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans f))
  refine ⟨w,?_⟩
  have j : b^2 ∣ 6*d := by
    have l : (b^2:ℤ) ∣ 6*((d:ℤ)*a+v*b) := dvd_mul_of_dvd_right f _
    rw [mul_add,← mul_assoc 6 v,e] at l
    have s : (b^2:ℤ) ∣ (d:ℤ)*t*b := by
      rw [sq]
      exact mul_dvd_mul (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr w) t) dvd_rfl
    have y := (dvd_add_left s).mp l
    rw [← mul_assoc] at y
    apply cancel_num (u.pow_left 2)
    push_cast
    exact y
  obtain ⟨v,hv⟩ := w
  rw [hv] at hd j
  rw [sq,show 6*(b*v)=b*(6*v) by ring,mul_dvd_mul_iff_left hb.ne'] at j
  exact (Nat.coprime_of_squarefree_mul hd).dvd_of_dvd_mul_right j

theorem odd_den (m : ℕ) (r : ℚ) (h : T r (m+1) = 0) :
    r.den ∣ 3 := by
  let n := 2*(m+1)+1
  let c := mass (J (m+1))
  let d := rad n
  have cd : c*d=n := by
    dsimp [c,d,n]
    rw [massJ]
    exact Nat.div_mul_cancel (Nat.prod_primeFactors_dvd _)
  have t : (2*(↑(m+1:ℕ):ℤ)+1)=(c:ℤ)*d := by
    exact_mod_cast cd.symm
  have ev : eval₂ (Int.castRingHom ℚ) r (J (m+1))=0 := by
    change eval₂RingHom (Int.castRingHom ℚ) r (T X (m+1)) = 0
    rw [T,map_add,map_mul,map_mul,map_ofNat,map_add,map_natCast,map_S,map_D]
    simpa [T] using h
  have f := last_two (J (m+1)) m (topJ _).1 r ev
  rw [(topJ _).2,t] at f
  have hc : c≠0 := fun e => by rw [e,zero_mul] at cd; unfold n at cd; omega
  have co : r.den.Coprime (r.num^(m+1)).natAbs := by
    rw [Int.natAbs_pow]
    exact r.reduced.symm.pow_right _
  have a := den_lift _ _ _ d _ (((m:ℤ)+1)*(m+2)*r.num^m) co hc r.den_pos
    (Nat.squarefree_prod_primeFactors _)
    (dvd_mul_of_dvd_left ((mass_iff _ _).mp dvd_rfl m) _) (by
      rw [← mul_assoc,second,← t]; push_cast; ring) f
  have b : r.den ∣ n := cd ▸ a.1.trans (dvd_mul_left _ _)
  have w : r.den.Coprime 2 := Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun l => by have := l.trans b; unfold n at this; omega))
  exact w.dvd_of_dvd_mul_left (show r.den ∣ 2*3 from a.2)

end
end Shevelev
