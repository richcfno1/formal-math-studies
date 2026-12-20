import Complement
import Words
import Period

namespace DigitsRH
noncomputable section
open Nat

variable {b k m x y z N : ℕ}

theorem topDigits (hb : 1<b) (h : Block b m x y) (hk : k ≤ m)
    (lo : b^m-1-x < b^(m-k)) : b^k ∣ y+1 := by
  obtain ⟨w,u⟩ := Block.exists_rev hb lo
  have v := u.extend hb (show m-k ≤ m by omega)
  rw [show m-(m-k)=k by omega] at v
  have e := (h.comp hb).1.unique hb v
  have d := (h.rev.lt hb)
  have r : b^m=(y+1)+b^k*w := by omega
  exact (Nat.dvd_add_iff_left (dvd_mul_right (b^k) w)).mpr
    (by rw [← r];exact pow_dvd_pow b hk)

theorem seedBounds (hb : 1<b) (hz : z<b^k) {l : ℕ} (hl : 2*k+2 ≤ l) :
    let B := b^l
    let M := (B-1)*(B-z)
    1<M ∧ M ≤ b^(2*l) ∧ b^(2*l)-M < b^(2*l-k) := by
  let B := b^l
  let M := (B-1)*(B-z)
  have a : (z+1)*b^k ≤ b^(2*k) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ hz
  have c : b^(2*k)<B := Nat.pow_lt_pow_right hb (by omega)
  have p : z+1<B := by
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) (a.trans_lt c)
  have e : M + B*(z+1)=B*B+z := by
    have g : B-z+z=B := by omega
    have f : B-1+1=B := by omega
    unfold M
    nlinarith only [congrArg (fun t => t*(B-z)) f,congrArg (fun t => B*t) g,g]
  have u : 1<M := by
    unfold M
    exact lt_of_lt_of_le (show 1 < B-z by omega)
      (Nat.le_mul_of_pos_left _ (by omega))
  have t : b^(2*l)=B*B := by rw [two_mul,pow_add]
  change 1<M ∧ M ≤ b^(2*l) ∧ b^(2*l)-M < b^(2*l-k)
  refine ⟨u,?_,?_⟩
  · rw [t];nlinarith
  apply Nat.lt_of_mul_lt_mul_right (a:=b^k)
  rw [←pow_add,Nat.sub_add_cancel (by omega : k ≤ 2*l),t]
  apply lt_of_le_of_lt (b:=B*(z+1)*b^k)
  · exact Nat.mul_le_mul_right _ (by omega)
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left (a.trans_lt c) (by omega : 0<B))

theorem seed (hb : 1<b) (hN : 0<N) (hz : z<b^k) :
    ∃ r m M H : ℕ, N ∣ b^r*M ∧ 1<M ∧ 0<m ∧ Block b m (M-1) H ∧
      b^k ≤ M ∧ b^(m-1) ≤ M-1 ∧ M*(b^m-H) ≡ z [MOD b^k] := by
  obtain ⟨r,l,hl,_,_,d⟩ := powers hb hN (2*(k+1)+2)
  let B := b^l
  let M := (B-1)*(B-z)
  obtain ⟨p,q,s⟩ := seedBounds hb (k:=k+1) (hz.trans_le (Nat.pow_le_pow_right (by omega) (by omega))) hl
  change 1<M at p
  change M ≤ b^(2*l) at q
  change b^(2*l)-M < b^(2*l-(k+1)) at s
  have hi : b^(2*l-1) ≤ M-1 := by
    have f : b^(2*l-1)*b=b^(2*l) := by rw [←pow_succ,show 2*l-1+1=2*l by omega]
    have g : 2*b^(2*l-1) ≤ b^(2*l) := by nlinarith
    have d := s.trans_le (Nat.pow_le_pow_right (by omega : 0<b) (by omega : 2*l-(k+1) ≤ 2*l-1))
    omega
  obtain ⟨H,h⟩ := Block.exists_rev hb (show M-1<b^(2*l) by omega)
  have c : k ≤ 2*l := by omega
  have a : b^k ∣ H+1 := topDigits hb h c (by
    have d := s.trans_le (Nat.pow_le_pow_right (by omega : 0<b) (by omega : 2*l-(k+1) ≤ 2*l-k))
    omega)
  refine ⟨r,2*l,M,H,?_,p,by omega,h,?_,hi,?_⟩
  · unfold M B; rw [←mul_assoc];exact dvd_mul_of_dvd_left d _
  · exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : k ≤ 2*l-1)) (by omega)
  have w := h.rev.lt hb
  have c1 : b^(2*l)-H ≡ 1 [MOD b^k] := by
    symm
    apply (Nat.modEq_iff_dvd' (show 1 ≤ b^(2*l)-H by omega)).mpr
    rw [Nat.sub_sub]
    exact Nat.dvd_sub (pow_dvd_pow b c) a
  have zB : z<B := hz.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have b0 : b^k ∣ B := pow_dvd_pow _ (by omega)
  have z1 : M ≡ z [MOD b^k] := by
    have l₁ := (Nat.modEq_zero_iff_dvd.mpr b0).mul_left (B-z)
    have l₂ := Nat.modEq_zero_iff_dvd.mpr b0
    have i : M + B = z + (B-z)*B := by
      unfold M
      nlinarith only [congrArg (fun t => t*(B-z)) (show B-1+1=B by omega),
        show B-z+z=B by omega]
    have e : M + B ≡ z + B [MOD b^k] := by
      rw [i];exact Nat.ModEq.add_left z (l₁.trans (by rw [mul_zero];exact l₂.symm))
    exact Nat.ModEq.add_right_cancel' B e
  simpa using z1.mul c1

end
end DigitsRH
