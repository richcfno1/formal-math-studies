import Basis
namespace DigitsRH
noncomputable section
open Nat

variable {N b t : ℕ}

theorem collision (hN : 0<N) (b : ℕ) :
    ∃ u v : ℕ, 0<v ∧ b^u ≡ b^(u+v) [MOD N] := by
  let f (i : Fin (N+1)) : Fin N := ⟨b^i.val%N, Nat.mod_lt _ hN⟩
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have r : b^i.val ≡ b^j.val [MOD N] := congrArg Fin.val e
  have aux (x y : ℕ) (p : x<y) (q : b^x ≡ b^y [MOD N]) :
      ∃ u v : ℕ, 0<v ∧ b^u ≡ b^(u+v) [MOD N] :=
    ⟨x,y-x,by omega,by rw [Nat.add_sub_of_le p.le];exact q⟩
  rcases lt_or_gt_of_ne ne with p|p
  · exact aux _ _ p r
  · exact aux _ _ p r.symm

theorem powers (hb : 1<b) (hN : 0<N) (M : ℕ) :
    ∃ r l : ℕ, M≤l ∧ 2≤r ∧ r-1 ≡ 1 [MOD b] ∧ N ∣ b^r*(b^l-1) := by
  obtain ⟨u,v,hv,e⟩ := collision hN b
  let r := b*u+2
  have p : u≤r := by unfold r;nlinarith
  have h (i : ℕ) : b^r ≡ b^r*b^(v*i) [MOD N] := by
    induction i with
    | zero => simp; rfl
    | succ i ih =>
      have c := e.mul_left (b^(r-u+v*i))
      rw [←pow_add,←pow_add,show r-u+v*i+u=r+v*i by omega,
        show r-u+v*i+(u+v)=r+v*(i+1) by rw [mul_add,mul_one];omega,
        pow_add b r,pow_add b r] at c
      exact ih.trans c
  refine ⟨r,v*M,by nlinarith,by unfold r;omega,?_,?_⟩
  · unfold r
    rw [show b*u+2-1=1+b*u by omega]
    exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right b u)) |>.trans
      (by simp; rfl)
  rw [Nat.mul_sub,mul_one]
  apply (Nat.modEq_iff_dvd' _).mp (h M)
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem period (hb : 1<b) (ht : 0<t) (h : t ≡ 1 [MOD b]) (M : ℕ) :
    ∃ e : ℕ, M≤e ∧ b^e ≡ 1 [MOD t] := by
  obtain ⟨r,e,c,_,_,d⟩ := powers hb ht M
  have g : Nat.Coprime t b := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
    change t%b = 1%b at h
    rw [h,Nat.mod_eq_of_lt hb]; simp
  refine ⟨e,c,?_⟩
  have f := (g.pow_right r).dvd_of_dvd_mul_left d
  exact ((Nat.modEq_iff_dvd' (show 1 ≤ b^e by exact Nat.one_le_pow _ _ (by omega))).mpr f).symm

end
end DigitsRH
