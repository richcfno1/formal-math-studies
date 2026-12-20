import Clear
import Minus

namespace Shevelev
noncomputable section


theorem small (x : ℚ) (h : x.den ∣ 3) (l : -1 ≤ 2*x) (u : x<0) :
    x= -1/3 := by
  obtain ⟨a,ha⟩ := h
  have b : (3:ℚ) = x.den*(a:ℚ) := by exact_mod_cast ha
  have e : 3*x=↑(x.num*(a:ℤ)) := by
    push_cast
    rw [b,← x.mul_den_eq_num]
    ring
  have t : (x.num*(a:ℤ))= -1 := by
    have s : 0 > (x.num*(a:ℤ)) := by
      have w : 0 > (↑(x.num*(a:ℤ)):ℚ) := by linarith
      exact_mod_cast w
    have y : -2 < (x.num*(a:ℤ)) := by
      have w : -2 < (↑(x.num*(a:ℤ)):ℚ) := by linarith
      exact_mod_cast w
    omega
  rw [t] at e
  push_cast at e
  linarith

theorem T_roots (x : ℚ) (m : ℕ) : T x m=0 ↔ m=1 ∧ x= -1/3 := by
  constructor
  · intro h
    have l : x<0 := by
      rcases lt_trichotomy x 0 with t|t|t
      · exact t
      · subst x
        rw [T_zero] at h
        exact False.elim ((by positivity : 0 < (m.factorial:ℚ)).ne' h)
      exact False.elim ((positive x t m).1.ne' h)
    have u : U (-x) m=0 := by
      have e := factor (-x) (by linarith) m
      rw [neg_neg,h] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (by
        simpa using d_nonzero (-x) (by linarith) m)
    have b : -1 ≤ 2*x := by
      by_contra! p
      exact (high (-x) (by linarith) m).1.ne' u
    have d : x.den ∣ 3 := by
      cases m with
      | zero => simp at h
      | succ m => exact odd_den m x h
    have v := small x d b l
    rw [show -x=1/3 by linarith] at u
    exact ⟨(third m).mp u,v⟩
  rintro ⟨rfl,rfl⟩
  norm_num [nextT,D]

theorem S_roots (x : ℚ) (m : ℕ) :
    S x x (m+1)=0 ↔ x=0 ∧ Odd m := by
  rcases lt_trichotomy x 0 with h|h|h
  · refine iff_of_false ?_ (fun e => h.ne e.1)
    intro v
    have t := twice x m
    have e := factor (-x) (by linarith) m
    rw [neg_neg] at e
    rw [v,e,mul_zero] at t
    have u : -1 < U (-x) m := by
      rcases le_or_gt (2*(-x)) 1 with l|l
      · exact (low _ (by linarith) l _).1
      linarith [(high _ l m).1]
    have d : D x m ≠ 0 := by simpa using d_nonzero (-x) (by linarith) m
    exact (mul_ne_zero d (by linarith : U (-x) m+1 ≠ 0)) (by linear_combination -t)
  · subst x; simp [S_zero]
  exact iff_of_false (positive x h m).2.ne' (fun e => h.ne' e.1)

end
end Shevelev
