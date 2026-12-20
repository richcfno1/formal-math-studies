import Seed
namespace DigitsRH
noncomputable section
open Nat

variable {b d m M H C k z : ℕ}

theorem revFactor (hb : 1<b) (hM : 1<M) (hm : 0<m)
    (h : Block b m (M-1) H) (hi : b^(m-1) ≤ M-1) (hd : m ≤ d) :
    R b (M*(b^d-1)) = (b^m-H)*(b^d-1) := by
  have r := ((h.extend hb hd).comp hb).1.app h
  have l : M ≤ b^d := by
    have := (h.extend hb hd).lt hb;omega
  have v := h.rev.lt hb
  have w := (h.extend hb hd).rev.lt hb
  have p := (h.lt hb)
  have a : b^d-1-(M-1) + b^d*(M-1) = M*(b^d-1) := by
    have g : b^d ≤ b^d*M := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,mul_comm M (b^d)];omega
  have c : H + b^m*(b^d-1-b^(d-m)*H) = (b^m-H)*(b^d-1) := by
    rw [Nat.mul_sub,←mul_assoc (b^m) (b^(d-m)),←pow_add,Nat.add_sub_of_le hd,
      Nat.sub_mul,Nat.mul_sub H,mul_one]
    have g : b^d*H ≤ b^m*(b^d-1) := by
      rw [show b^d*H=b^m*(b^(d-m)*H) by rw [← mul_assoc,←pow_add,Nat.add_sub_of_le hd]]
      exact Nat.mul_le_mul_left _ (by omega)
    have t : H ≤ b^d*H := Nat.le_mul_of_pos_left _ (by positivity)
    rw [mul_comm H (b^d)];omega
  rw [a,c,show d+m=d+(m-1)+1 by omega] at r
  apply r.canonical hb
  rw [← a,pow_add]
  exact le_trans (Nat.mul_le_mul_left _ hi) (Nat.le_add_left _ _)

def product (b C d : ℕ) := C*(b^d-1)^2

theorem expand (hc : 0<C) (h : 2*C<b^d) :
    product b C d = C + b^d*((b^d-1-(2*C-1))+b^d*(C-1)) := by
  let A := b^d
  have e : A-1+1=A := by unfold A;omega
  have r : C-1+1=C := by omega
  have f : A-1-(2*C-1)+2*C=A := by unfold A;omega
  change C*(A-1)^2=C+A*((A-1-(2*C-1))+A*(C-1))
  nlinarith only [congrArg (fun t => A*t) f,congrArg (fun t => A^2*t) r,
    congrArg (fun t => C*t^2) e,congrArg (fun t => C*t) e]

theorem product_sum (hb : 1<b) (hc : 0<C) (h : 2*C<b^d) :
    S b (product b C d) + S b (2*C-1) = S b C + d*(b-1) + S b (C-1) := by
  rw [expand hc h,S_split hb (show C<b^d by omega),S_split hb
    (show b^d-1-(2*C-1)<b^d by omega)]
  have := S_complement hb (show 2*C-1<b^d by omega)
  omega

theorem product_has (hb : 1<b) (hc : 0<C) (h : 2*C<b^d)
    (hz : z<b^k) (hC : C ≡ z [MOD b^k]) (p : b^k ≤ C) :
    Has b k z (product b C d) := by
  have b0 : b^k ∣ b^d := pow_dvd_pow b (by
    by_contra! e
    have := Nat.pow_le_pow_right (by omega : 0<b) e.le
    omega)
  have v : product b C d ≡ z [MOD b^k] := by
    rw [expand hc h]
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      (by rw [Nat.add_sub_cancel_left];exact dvd_mul_of_dvd_left b0 _)).symm.trans hC
  have a : b^k ≤ product b C d := by rw [expand hc h];omega
  obtain ⟨u,e⟩ := (Nat.modEq_iff_dvd' (by omega : z ≤ product b C d)).mp v.symm
  have r : 0<u := by
    by_contra! f
    rw [show u=0 by omega,mul_zero] at e
    omega
  exact ⟨0,u,0,r,by simp,by simp;omega⟩

end
end DigitsRH
