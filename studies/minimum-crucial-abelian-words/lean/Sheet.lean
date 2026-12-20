import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

namespace Minimum

def tick {R : Type} [DecidableEq R] (i j : R) : ℕ := if i=j then 1 else 0

/-- Projection on the rare letters. k = B+1. The two ordinary anchor rows
have anchor-column entries B and k and common rare entries y. -/
structure Sheet (R : Type) [DecidableEq R] where
  k : ℕ
  B : ℕ
  tau : ℕ
  size : 4 ≤ k
  gap : k=B+1
  terminal : B≤tau
  M : R → R → ℕ
  b : R → ℕ
  y : R → ℕ
  high : ∀ i, y i ≤ B
  limit : ∀ i, b i ≤ B
  pos : ∀ i, 0 < M i i
  mono : ∀ i j, M i j ≤ y j
  lower : ∀ i j t s, 0<t → t≤k → 0<s → s≤k → s*B<t*b i →
    s*y j + tick i j ≤ t*M i j
  upper : ∀ i j t s, 0<t → t≤k → 0<s → s≤k → t*b i<s*k →
    t*M i j ≤ s*y j + tick i j
  cross : ∀ i j t s, i≠j → 0<t → t≤k → 0<s → s≤k →
    t*M i i > s*M j i+1 → s*M j j ≤ t*M i j+1
  det : ∀ i j, i≠j → M i j*M j i < M i i*M j j
  zeroCase : ∀ i j, i≠j → b i=0 → b j≠0 → k*M i i ≤ M j i+1
  lastCase : tau=B → ∀ i, 0<b i → b i<B → ∀ j, k*M i j ≤ b i*y j+tick i j

namespace Sheet
variable {R : Type} [DecidableEq R] (S : Sheet R) {i j : R}

theorem big : 3 ≤ S.B := by have := S.size; have := S.gap; omega
theorem kp : 0 < S.k := by have := S.size; omega
theorem yp (i : R) : 0 < S.y i := Nat.lt_of_lt_of_le (S.pos i) (S.mono i i)
theorem yk (i : R) : S.y i < S.k := by have := S.high i; have := S.gap; omega

theorem bounds (hb : 0<S.b i) (j : R) :
    S.b i*S.y j + tick i j ≤ S.k*S.M i j ∧
    S.B*S.M i j ≤ S.b i*S.y j + tick i j := by
  have h := S.limit i
  have g := S.gap
  have := S.big
  exact ⟨S.lower i j S.k (S.b i) S.kp le_rfl hb (by omega) (by nlinarith),
    S.upper i j S.B (S.b i) (by omega) (by omega) hb (by omega) (by nlinarith)⟩

theorem diagonal (i : R) : S.b i*S.y i ≤ S.B*S.M i i := by
  by_contra hn
  have hy := S.yk i
  have h := S.mono i i
  have g := S.lower i i (S.y i) (S.M i i) (S.yp i) (by omega) (S.pos i)
    (by omega) (by nlinarith)
  simp [tick] at g
  nlinarith

theorem other (hb : 0<S.b i) (ne : i≠j) :
    S.b i*S.y j ≤ S.k*S.M i j ∧ S.B*S.M i j ≤ S.b i*S.y j := by
  simpa [tick,ne] using S.bounds hb j

theorem offpos (hb : 0<S.b i) (ne : i≠j) : 0<S.M i j := by
  have lt := Nat.mul_pos hb (S.yp j)
  have u := (S.other hb ne).1
  by_contra hn
  rw [show S.M i j = 0 by omega,Nat.mul_zero] at u
  omega

theorem zero (hb : S.b i=0) : S.M i i=1 ∧ S.y i=S.B ∧ ∀ j, i≠j → S.M i j=0 := by
  have h (j : R) := S.upper i j S.k 1 S.kp le_rfl (by omega) S.kp
    (by simp [hb,S.kp])
  have v := h i
  simp [tick] at v
  have p := S.pos i
  have l := S.high i
  have g := S.gap
  have a : S.M i i=1 := by
    by_contra hn
    have t := Nat.mul_le_mul_left S.k (show 2 ≤ S.M i i by omega)
    omega
  refine ⟨a,by rw [a,Nat.mul_one] at v; omega,?_⟩
  intro j ne
  have u := h j
  simp [tick,ne] at u
  have := S.yk j
  by_contra hn
  have t := Nat.mul_le_mul_left S.k (show 1 ≤ S.M i j by omega)
  omega

theorem zero_forces (hb : S.b i=0) (ne : i≠j) : S.b j=S.B := by
  have z := S.zero hb
  have hj : S.b j≠0 := by
    intro hz
    have f := (S.zero hz).2.2 i ne.symm
    have m := z.2.2 j ne
    have w := S.size
    have u := S.cross i j S.k S.k ne S.kp le_rfl S.kp le_rfl (by
      rw [z.1, f,Nat.mul_one,Nat.mul_zero]; omega)
    rw [m, (S.zero hz).1,Nat.mul_one,Nat.mul_zero] at u
    omega
  have u := S.zeroCase i j ne hb hj
  rw [z.1,Nat.mul_one] at u
  have a := S.mono j i
  have b := (S.other (Nat.pos_of_ne_zero hj) ne.symm).2
  rw [z.2.1] at a b
  have g := S.gap
  have := S.limit j
  have h := S.big
  have v : S.M j i=S.B := by omega
  rw [v,Nat.mul_comm (S.b j)] at b
  have := Nat.le_of_mul_le_mul_left b (show 0<S.B by omega)
  omega

end Sheet
end Minimum
