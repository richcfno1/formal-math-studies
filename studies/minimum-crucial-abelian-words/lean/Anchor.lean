import Density
namespace Minimum.Profile
open Finset

variable {n k : ℕ} (P : Profile n k)
structure Anchor where
  i : Fin n
  r : Fin n
  ir : P.p i < P.p r
  ig : i ∈ P.good
  rg : r ∈ P.good
  own : P.M i i=k

abbrev B (_ : Profile n k) := k-1
theorem gap : k=P.B+1 := by have := P.size; unfold B;omega
theorem bp : 0<P.B := by have := P.gap;have := P.size;omega

theorem rareN (e : P.rare) : e.val≠P.N := (P.mem.mp e.property).1
theorem low (e : P.rare) : P.y e.val<k := (P.mem.mp e.property).2
theorem notgood (e : P.rare) {i : Fin n} (g : i ∈ P.good) : e.val≠i := by
  have h := P.low e
  have a := (mem_filter.mp g).2.2.1
  intro he
  rw [he] at h
  omega

theorem determinant (e q : P.rare) (ne : e≠q) :
    P.M e q*P.M q e < P.M e e*P.M q q := by
  have h : e.val≠q.val := fun h => ne (Subtype.ext h)
  have a := P.pos e
  have b := P.pos q
  by_cases z : P.M e q=0
  · rw [z,Nat.zero_mul];exact Nat.mul_pos a b
  have le : P.M q q ≤ k := (P.mono (P.last q) q).trans (P.low q).le
  have lq : P.M e q ≤ k := (P.mono (P.last e) q).trans (P.low q).le
  have c := P.cmp (i:=e.val) (j:=q.val) q.val b le (Nat.pos_of_ne_zero z) lq (by
    simp [tick,h,Nat.mul_comm (P.M q q)])
  have u := P.compare q e e (P.M e q) (P.M q q) (Nat.pos_of_ne_zero z) lq b le c.le
  simp [tick,h.symm] at u
  rw [Nat.mul_comm (P.M e e)]
  omega

namespace Anchor
variable {P} (A : Anchor P)
theorem rN : A.r≠P.N := (mem_filter.mp A.rg).2.1
theorem iN : A.i≠P.N := (mem_filter.mp A.ig).2.1
theorem yr : P.M P.N A.r=k := (mem_filter.mp A.rg).2.2.1

theorem near : P.B * P.p P.N < k * P.p A.i := by
  have g := P.gap
  have s := P.size
  have a : P.M P.N A.i=k := (mem_filter.mp A.ig).2.2.1
  apply P.cmp A.i P.kp le_rfl P.bp (by omega)
  simp [tick,A.iN.symm,A.own,a]
  nlinarith

theorem late (x : Fin n) : P.B*P.y x ≤ k*P.M A.i x + tick P.N x := by
  have g := P.gap
  have u := P.compare P.N A.i x P.B k P.bp (by omega) P.kp le_rfl A.near.le
  unfold y
  omega

theorem exact_r : P.M A.i A.r=P.B := by
  have g := P.gap
  have ne : A.i≠A.r := fun h => (Nat.ne_of_lt A.ir) (congrArg _ h)
  have t := P.less ne A.ir.le
  have v := P.mono (P.last A.r) A.r
  rw [A.yr] at v
  have u := A.late A.r
  simp [y,tick,A.yr,A.rN.symm,Nat.mul_comm P.B] at u
  have := Nat.le_of_mul_le_mul_left u P.kp
  omega

theorem exact_q (q : P.rare) : P.M A.i q=P.y q := by
  have a := A.late q
  simp only [tick,Ne.symm (P.rareN q),ite_false,Nat.add_zero] at a
  have g := P.gap
  have h : P.M A.i q ≤ P.y q := P.mono (P.last A.i) q
  have y := P.low q
  by_contra hn
  have f := Nat.mul_le_mul_left P.B (show P.M A.i q+1≤P.y q by omega)
  have := congrArg (· * P.M A.i q) g
  have l : P.M A.i q<P.y q := lt_of_le_of_ne h hn
  linarith

theorem terminal (A : Anchor P) : P.B≤P.y P.N := by
  have a := A.late P.N
  simp only [tick,ite_true] at a
  have t : P.M A.i P.N<P.y P.N := P.less A.iN (P.last _)
  have f := Nat.mul_le_mul_left k (show P.M A.i P.N+1≤P.y P.N from t)
  have g := congrArg (· * P.y P.N) P.gap
  have := P.gap
  linarith

theorem small_b (A : Anchor P) (e : P.rare) : P.M e A.r≤P.B := by
  have a : P.p e≤P.p A.i := by
    by_contra hn
    have t := P.less (Ne.symm (P.notgood e A.ig)) (le_of_not_ge hn)
    rw [A.exact_q e] at t
    exact Nat.not_le_of_lt t (P.mono (P.last e) e)
  rw [←A.exact_r]
  exact P.mono a _

end Anchor
end Minimum.Profile
