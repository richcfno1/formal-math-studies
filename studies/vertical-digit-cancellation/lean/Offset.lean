import Digits
import Mathlib.Data.Nat.Log

namespace Vertical
namespace Upper

def Readout (k N D p q t w : ℕ) (side : Bool) : Prop :=
  0 < p ∧ p*D=q*N ∧
  (if side then 9*N+p*w=10*(t*p)*10^k else 9*N=10*(t*p)*10^k+p*w)

theorem unique {k N D p q t w N' D' : ℕ} {side : Bool}
    (a : Readout k N D p q t w side) (b : Readout k N' D' p q t w side) :
    N=N' ∧ D=D' := by
  have ne : N=N' := by
    have x := a.2.2
    have y := b.2.2
    cases side <;> simp at x y <;> omega
  subst N'
  exact ⟨rfl,Nat.mul_left_cancel a.1 (a.2.1.trans b.2.1.symm)⟩

theorem nonzero {h k b : ℕ} (hh : 0 < h ∧ h < 10) (hb : b < 10^k) :
    h*10^k ≠ 9*b := by
  intro e
  have a : h*10^k%9=h%9 := by
    rw [Nat.mul_mod,Nat.pow_mod]
    norm_num
  have g : h=9 := by omega
  subst h
  omega

theorem offset {h N k b p t : ℕ} (hh : 0 < h ∧ h < 10) (hb : b < 10^k)
    (e : 9*N+h*10^k=10*(t*p)*10^k+9*b) (div : p ∣ N) :
    ∃ (w : ℕ) (side : Bool), 0 < w ∧ p*w < 10^(k+1) ∧
      (if side then 9*N+p*w=10*(t*p)*10^k else 9*N=10*(t*p)*10^k+p*w) := by
  obtain ⟨z,rfl⟩ := div
  have cap : h*10^k < 10^(k+1) := by
    rw [pow_succ,mul_comm]
    exact (Nat.mul_lt_mul_left (by positivity : 0 < 10^k)).mpr hh.2
  have cap' : 9*b < 10^(k+1) := by rw [pow_succ]; omega
  have ne := nonzero hh hb
  rcases lt_trichotomy (9*z) (10*t*10^k) with a|a|a
  · refine ⟨10*t*10^k-9*z,true,by omega,?_,?_⟩
    · rw [Nat.mul_sub]
      have : p*(10*t*10^k) < p*(9*z) + 10^(k+1) := by nlinarith
      omega
    · simp only [ite_true,Nat.mul_sub]
      have := Nat.mul_le_mul_left p a.le
      rw [show 9*(p*z)=p*(9*z) by ring,show 10*(t*p)*10^k=p*(10*t*10^k) by ring]
      omega
  · exfalso
    apply ne
    nlinarith [congrArg (fun x => p*x) a]
  · refine ⟨9*z-10*t*10^k,false,by omega,?_,?_⟩
    · rw [Nat.mul_sub]
      have : p*(9*z) < p*(10*t*10^k) + 10^(k+1) := by nlinarith
      omega
    · simp only [Bool.false_eq_true,ite_false,Nat.mul_sub]
      have := Nat.mul_le_mul_left p a.le
      rw [show 9*(p*z)=p*(9*z) by ring,show 10*(t*p)*10^k=p*(10*t*10^k) by ring]
      omega

theorem coordinates {h n N D k : ℕ} (hh : 0 < h ∧ h < 10) (mark : Mark h n N D k) :
    ∃ (p q t w : ℕ) (side : Bool), Readout k N D p q t w side ∧
      q ≤ p ∧ 0 < t ∧ 0 < w ∧ t*p < 10^(n-k) ∧ p*w < 10^(k+1) := by
  obtain ⟨l,_,lt,hk,a,b,c,d,hb,hd,N₀,D₀,_,e⟩ := mark
  have bk : 0 < (10:ℕ)^k := by positivity
  let P := 9*a+h
  let Q := 9*c+h
  have pp : 0 < P := by unfold P; omega
  have rel : P*D=Q*N := by
    apply Nat.mul_right_cancel bk
    have a₁ : P*10^k+(a*10^k+b)=N := by unfold P; rw [N₀]; ring
    have a₂ : Q*10^k+(c*10^k+d)=D := by unfold Q; rw [D₀]; ring
    linear_combination D*a₁ - N*a₂ + e
  let t := P.gcd Q
  let p := P/t
  let q := Q/t
  have tp : t*p=P := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have tq : t*q=Q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have pt : 0 < t := Nat.gcd_pos_of_pos_left Q pp
  have gp : 0 < p := Nat.pos_of_mul_pos_left (tp.symm ▸ pp : 0 < t*p)
  have cop : p.Coprime q := Nat.coprime_div_gcd_div_gcd pt
  have rd : p*D=q*N := by
    apply Nat.mul_left_cancel pt
    rw [← mul_assoc,← mul_assoc,tp,tq,rel]
  have div : p ∣ N := cop.dvd_of_dvd_mul_left ⟨D,rd.symm⟩
  have off : 9*N+h*10^k=10*(t*p)*10^k+9*b := by rw [tp,N₀]; unfold P; ring
  obtain ⟨w,side,pw,cap,read⟩ := offset hh hb off div
  refine ⟨p,q,t,w,side,⟨gp,rd,read⟩,?_,pt,pw,?_,cap⟩
  · by_contra! a
    exact (ne_of_lt (((Nat.mul_lt_mul_left gp).mpr lt).trans
      ((Nat.mul_lt_mul_right l.pos).mpr a))) rd
  · rw [tp]
    apply (Nat.mul_lt_mul_right bk).mp
    rw [Nat.pow_sub_mul_pow 10 hk.le]
    apply lt_of_le_of_lt _ l.2
    rw [N₀]
    unfold P
    nlinarith

end Upper
end Vertical
