import Copies
import Carry
namespace DigitsRH
noncomputable section
open Nat

variable {b N r x k z : ℕ}

theorem additive (hb : 1<b) (hN : 0<N) (hz : z<b^k) :
    ∃ n : ℕ, N ∣ n ∧ Has b k z n ∧ ARH b n := by
  obtain ⟨r,l,c,hr,g,a⟩ := powers hb hN 1
  obtain ⟨w,A,D,n,h,p,u,v,d⟩ := tuned hb hr g hz
  obtain ⟨f,sg,s⟩ := wrap_props hb hr h p u v
  let m := b^l-1
  have h0 : 1 < b^l := one_lt_pow₀ hb (by omega)
  have hm : 0<m := by unfold m;omega
  have hp : 0<wrap b r w A := by unfold wrap;omega
  have dp : N ∣ m*(wrap b r w A + R b (wrap b r w A)) := by
    rw [mul_comm];exact a.trans (Nat.mul_dvd_mul_right f m)
  have e : b^l ≡ 1 [MOD m] := ((Nat.modEq_iff_dvd' h0.le).mpr (dvd_refl _)).symm
  let L := l*(wrap b r w A+R b (wrap b r w A))
  let T := wrap b r w A+R b (wrap b r w A)
  have hl : T < b^L := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ c) (Nat.lt_pow_self hb)
  have e1 : b^L ≡ 1 [MOD m] := by
    unfold L
    rw [pow_mul];simpa using e.pow T
  refine ⟨_,?_,?_,repeatARH hb hp (by rw [s];exact d) hm hl e1⟩
  · rw [mul_comm];exact dp.trans (Nat.mul_dvd_mul_right (copies_div e1) _)
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [eq,copies_mul]
  exact sg.high hb hl _

end
end DigitsRH
