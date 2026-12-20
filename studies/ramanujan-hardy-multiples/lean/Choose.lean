import Tuning
namespace DigitsRH
noncomputable section
open Nat

variable {b t r w k z A : ℕ}

def wrap (b r w A : ℕ) := 1+b^(r+1)*A+b^(r+w+2)*(b^r-1)

theorem periodFull (hb : 1<b) (ht : 0<t) (h : t ≡ 1 [MOD b]) (M : ℕ) :
    ∃ e : ℕ, M≤e ∧ b^e ≡ 1 [MOD (b-1)*t] := by
  have g : Nat.Coprime t b := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
    change t%b = 1%b at h
    rw [h,Nat.mod_eq_of_lt hb];simp
  have p : Nat.Coprime ((b-1)*t) b :=
    ((Nat.coprime_self_sub_left hb.le).mpr (Nat.coprime_one_left _)).mul_left g
  obtain ⟨j,e,c,_,_,d⟩ := powers hb (show 0<(b-1)*t from Nat.mul_pos (by omega) ht) M
  have v := (p.pow_right j).dvd_of_dvd_mul_left d
  exact ⟨e,c,((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr v).symm⟩

theorem wrap_base (hb : 1<b) {u v J : ℕ} (h : S b z+u+v+1=(b-1)*J) (r : ℕ) :
    b-1 ∣ wrap b r 4 (z+u+v*b) := by
  have a : b ≡ 1 [MOD b-1] := ((Nat.modEq_iff_dvd' hb.le).mpr (dvd_refl _)).symm
  have l : 1+b^(r+1)*(z+u+v*b) ≡ 0 [MOD b-1] := by
    have p := (a.pow (r+1)).mul (((S_mod hb z).add_right u).add (a.mul_left v))
    rw [one_pow,one_mul,mul_one] at p
    refine (p.add_left 1).trans ?_
    rw [Nat.add_comm 1,h]; exact modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  exact Nat.dvd_add (modEq_zero_iff_dvd.mp l) (dvd_mul_of_dvd_right
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0<b))).mp
      (by simpa using (a.pow r).symm)) _)

theorem tuned (hb : 1<b) (hr : 2≤r) (h : r-1 ≡ 1 [MOD b]) (hz : z < b^k) :
    ∃ w A D n : ℕ, Block b w A D ∧ A+D < b^w ∧ Segment b k z (A+D) w ∧
      S b (A+D)=2*n ∧ 2+(r-1)*(b-1)+2*n ∣ wrap b r w A := by
  obtain ⟨t,u,J,f,ht,c,p,g⟩ := sizes hb hr h (S b z)
  let s := (b-1)*t
  obtain ⟨e,l,he⟩ := periodFull hb ht c (r+k+4)
  obtain ⟨v,zv⟩ := wrap_base hb p r
  have a := he.of_dvd (dvd_mul_left t (b-1))
  obtain ⟨m,lo,hi,mp⟩ := tune ht a (by omega : r+1 ≤ e) v (b*coin b)
  obtain ⟨x,y,hx,hy,q⟩ := represent hb lo (hi.trans g)
  obtain ⟨A,⟨w,D,bw,ew,cw,sg,sm⟩,ap⟩ := assemble hb hz he (by omega) (by omega) hx hy
  refine ⟨w,A,D,_,bw,cw,sg,sm,?_⟩
  have eq : 2+(r-1)*(b-1)+2*(S b z+u+coin b)=s := by
    unfold s
    rw [f];nlinarith only [p]
  rw [eq]
  rw [←q] at ap
  have e1 : b^(r+w+2) ≡ b^(r+4+2) [MOD s] := by
    rw [pow_add,pow_add b r w,pow_add b (r+4),pow_add b r 4]
    exact (ew.mul_left _).mul_right _
  have j := ((ap.mul_left (b^(r+1))).add_left 1).add (e1.mul_right (b^r-1))
  have target : 1+b^(r+1)*(z+u+coin b*b+(b-1)*m)+b^(r+4+2)*(b^r-1) =
      (b-1)*(v+b^(r+1)*m) := by
    rw [mul_add (b-1) v,←zv,wrap];ring
  rw [target] at j
  exact (j.dvd_iff (dvd_refl s)).mpr (Nat.mul_dvd_mul_left _ (modEq_zero_iff_dvd.mp mp))

end
end DigitsRH
