import Limit.Uniform.Long

namespace Uniform
open LimitWords

namespace Config
variable {c : Config}

/-- Maintain safety both at the current level and at its immediate successor.
Then all short comparisons in the next step use second-level windows. -/
theorem build (h : c.Checked) (ha : 3 ≤ c.a) (k : Nat) :
    ∃ m : Nat, k ≤ m ∧ 0 < m ∧ ∃ (u : Bits) (s : States),
      Clean u ∧ Loop c.a m u s ∧ Good c.a m s ∧
      Good c.a (c.q*m) (c.lift u s) := by
  induction k with
  | zero =>
    exact ⟨c.m, Nat.zero_le _, h.alg.mpos, c.base, c.start,
      clean_base h, base_loop h.alg, good_base h, good_first h⟩
  | succ k ih =>
    obtain ⟨m,km,pos,u,s,clean,loop,_,good⟩ := ih
    have hl := lift_loop h.alg loop
    have qge := Nat.mul_le_mul_right m h.alg.qge
    refine ⟨c.q*m, by omega, Nat.mul_pos h.alg.qpos pos, c.expand u,
      c.lift u s, clean_expand h clean, hl, good, ?_⟩
    intro i p hp hpm
    by_cases sm : p < c.limit
    · exact short h clean (lift_loop h.alg hl).toTracks i p hp sm
    · exact long h ha hl good i p hp hpm (Nat.le_of_not_lt sm)

theorem result (h : c.Checked) (ha : 3 ≤ c.a) : Circles (c.a+1) := by
  intro N
  obtain ⟨m,hm,_,u,s,_,loop,g,_⟩ := build h ha N
  let w : Nat → Fin (c.a+1) :=
    fun i => ⟨read s i, Nat.lt_succ_of_le ((loop.bij i).bound 0 (Nat.zero_le _))⟩
  refine ⟨m, hm, w, fun i => Fin.ext (loop.ret i 0 (Nat.zero_le _)), ?_⟩
  intro i p hp hpm per
  apply g i p hp hpm
  intro j hj
  exact congrArg Fin.val (per j hj)

end Config
end Uniform
