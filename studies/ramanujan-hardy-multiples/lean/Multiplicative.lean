import Product
namespace DigitsRH
noncomputable section
open Nat

variable {b C x k z N : ℕ}

theorem selectWidth (hb : 1<b) (hc : 0<C) (m r : ℕ) :
    ∃ d q : ℕ, m≤d ∧ r≤q ∧ 2*C<b^d ∧ S b (product b C d)=(b-1)*b^q := by
  let l := m+2*C
  have hl : 2*C<b^l := lt_of_le_of_lt (by unfold l;omega) (Nat.lt_pow_self hb)
  have p : b-1 ∣ product b C l := by
    have a : b ≡ 1 [MOD b-1] := ((Nat.modEq_iff_dvd' hb.le).mpr (dvd_refl _)).symm
    have w := a.pow l
    rw [one_pow] at w
    have d := (Nat.modEq_iff_dvd' (show 1 ≤ b^l by exact Nat.one_le_pow _ _ (by omega))).mp w.symm
    rw [product,sq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d _) _
  have a := (S_mod hb (product b C l)).symm.trans (modEq_zero_iff_dvd.mpr p)
  obtain ⟨s,e⟩ := modEq_zero_iff_dvd.mp a
  let q := s+r
  let d := l+(b^q-s)
  have c : s≤b^q := le_trans (by unfold q;omega : s≤q) (Nat.lt_pow_self hb).le
  have v : 2*C<b^d := hl.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
  refine ⟨d,q,by unfold d l;omega,by unfold q;omega,v,?_⟩
  have u := product_sum hb hc hl
  have t := product_sum hb hc v
  have f : d+s=l+b^q := by unfold d;omega
  nlinarith only [t,u,e,congrArg (fun y => y*(b-1)) f]

theorem multiplicative (hb : 1<b) (hN : 0<N) (hz : z<b^k) :
    ∃ n : ℕ, N ∣ n ∧ Has b k z n ∧ MRH b n ∧ Niven b n := by
  obtain ⟨r,m,M,H,v,p,s,h,t,u,w⟩ := seed hb hN hz
  let C := M*(b^m-H)
  have hlt := h.rev.lt hb
  have g : b^k ≤ C := t.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hc : 0<C := lt_of_lt_of_le (by positivity) g
  obtain ⟨d,q,i,j,a,c⟩ := selectWidth hb hc m r
  let X := b^q*(M*(b^d-1))
  let n := b^q*product b C d
  have pd : 0<b^d-1 := by omega
  have hX : 0<X := by unfold X; positivity
  have hn : 0<n := by unfold n product; positivity
  have f : n=X*R b X := by
    unfold X n product C
    rw [R_shift hb,revFactor hb p s h u i]; ring
  have e : N ∣ X := by
    unfold X
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (v.trans (Nat.mul_dvd_mul_right (pow_dvd_pow b j) M)) _
  have ds : S b n=(b-1)*b^q := by unfold n;rw [S_shift hb,c]
  have l : b-1 ∣ b^d-1 := by
    have r : b ≡ 1 [MOD b-1] := ((Nat.modEq_iff_dvd' hb.le).mpr (dvd_refl _)).symm
    have t := r.pow d
    rw [one_pow] at t
    exact (Nat.modEq_iff_dvd' (show 1 ≤ b^d by omega)).mp t.symm
  have ex : S b n ∣ X := by
    rw [ds,mul_comm]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right l M)
  refine ⟨n,by rw [f];exact dvd_mul_of_dvd_left e _,(product_has hb hc a hz w g).shift hb q,
    ⟨hn,?_⟩,hn,by exact dvd_trans (ex) (f.symm ▸ dvd_mul_right X (R b X))⟩
  obtain ⟨a,eq⟩ := ex
  have pa : 0<a := by
    by_contra! no
    rw [eq,show a=0 by omega,mul_zero] at hX;omega
  exact ⟨a,pa,by rw [←eq];exact f⟩
end
end DigitsRH
