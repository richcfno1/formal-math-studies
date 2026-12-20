import Choose
namespace DigitsRH
noncomputable section
open Nat

variable {b r w k z A D n : ℕ}

theorem wrap_block (hb : 1<b) (hr : 2≤r) (h : Block b w A D) :
    Block b (r+w+2+r) (wrap b r w A)
      ((b^r-1)+b^r*(b*D+b^(w+2)*b^(r-1))) := by
  have q := (Block.unit hb (show 0+1≤r by omega)).app
    (((Block.zeros hb 1).app h).app (Block.zeros hb 1))
  have g := q.app (full hb r).1
  simp only [pow_zero,pow_one,mul_zero,add_zero,zero_add] at g
  rw [show r+(1+w+1)=r+w+2 by omega] at g
  convert g using 1
  · unfold wrap;rw [pow_succ]; ring
  · rw [show w+2=1+w+1 by omega]

theorem wrap_reverse (hb : 1<b) (hr : 2≤r) (h : Block b w A D) :
    R b (wrap b r w A) = (b^r-1)+b^r*(b*D+b^(w+2)*b^(r-1)) := by
  have g := wrap_block hb hr h
  rw [show r+w+2+r=r+w+2+(r-1)+1 by omega] at g
  apply g.canonical hb
  rw [wrap,pow_add b (r+w+2)]
  have d : b^(r-1)<b^r := Nat.pow_lt_pow_right hb (by omega)
  exact (Nat.mul_le_mul_left _ (by omega : b^(r-1) ≤ b^r-1)).trans (Nat.le_add_left _ _)

theorem wrap_eq (hb : 1<b) (hr : 2≤r) (h : Block b w A D) :
    wrap b r w A + R b (wrap b r w A) =
    b^r*((1+b*(A+D))+b^(w+2)*((b^(r-1)-1)+b^r)) := by
  rw [wrap_reverse hb hr h,wrap,pow_succ b r,show r+w+2=r+(w+2) by omega,pow_add b r]
  have e : b^r-1+1=b^r := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  have f : b^(r-1)-1+1=b^(r-1) := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  nlinarith only [e,congrArg (fun t => b^r*b^(w+2)*t) e,congrArg (fun t => b^r*b^(w+2)*t) f]

theorem wrap_props (hb : 1<b) (hr : 2≤r) (h : Block b w A D) (c : A+D < b^w)
    (sg : Segment b k z (A+D) w) (sm : S b (A+D)=2*n) :
    let T := wrap b r w A + R b (wrap b r w A)
    b^r ∣ T ∧ Has b k z T ∧ S b T = 2+(r-1)*(b-1)+2*n := by
  dsimp only
  rw [wrap_eq hb hr h]
  have a : b^(r-1)-1 < b^r := by
    have := Nat.pow_lt_pow_right hb (by omega : r-1<r)
    omega
  have q : 1+b*(A+D) < b^(w+2) := by
    have v := join_lt (by simpa using hb : 1<b^1) c
    rw [pow_one] at v
    exact v.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨dvd_mul_right _ _,?_,?_⟩
  · have l := sg.low (by simpa using hb : 1<b^1)
    rw [pow_one] at l
    have u : Segment b k z (1+b*(A+D)) (w+2) := by
      obtain ⟨j,d,v,r,s,g⟩ := l
      exact ⟨j,d,v,by omega,s,g⟩
    exact (u.finish hb (by positivity)).shift hb r
  have f : S b ((b^(r-1)-1)+b^r) = (r-1)*(b-1)+1 := by
    simpa [(full hb (r-1)).2,unitSum hb hb] using S_split hb a 1
  have l := S_split hb (by simpa using hb : 1<b^1) (A+D)
  rw [pow_one,unitSum hb hb,sm] at l
  rw [S_shift hb,S_split hb q,f,l]
  omega

end
end DigitsRH
