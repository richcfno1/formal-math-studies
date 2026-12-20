import Game

namespace Critical
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {X Y : Pos n} {D : Pick n} {k r m : ℕ}

def Agree (m : ℕ) (X Y : Pos n) :=
  ∀ i, X i = Y i ∨ (m<X i ∧ m≤Y i)

theorem Agree.left (h : Agree m X Y) (u : Legal k Y D) : Legal k X D := by
  refine ⟨u.1,u.2.1,fun i t => ?_⟩
  have := h i
  have := u.2.2 i t
  omega

theorem Agree.right (h : Agree m X Y) (p : 0<m) (u : Legal k X D) : Legal k Y D := by
  refine ⟨u.1,u.2.1,fun i t => ?_⟩
  have := h i
  have := u.2.2 i t
  omega

theorem Agree.step (h : Agree m X Y) (p : r<m) (D : Pick n) :
    Agree r (after X D) (after Y D) := by
  intro i
  have := h i
  unfold after
  split <;> omega

theorem Agree.back (h : Agree m X Y) (p : r+1<m) (D : Pick n) :
    Agree r (after Y D) (after X D) := by
  intro i
  have := h i
  unfold after
  split <;> omega

theorem optimal_of_pos (p : 0<R k X) :
    ∃ D, Legal k X D ∧ R k X=R k (after X D)+1 := by
  apply optimal
  by_contra h
  rw [terminal h] at p
  omega

theorem preserve (k : ℕ) (X Y : Pos n) (h : Agree (R k X) X Y) : R k Y = R k X := by
  generalize e : R k X = m at h ⊢
  induction m using Nat.strong_induction_on generalizing X Y with
  | ind m ih =>
    have forward (D : Pick n) (p : R k (after X D)<m) :
        R k (after Y D)=R k (after X D) := ih _ p _ _ rfl (h.step p D)
    by_cases even : R k X%2=0
    · have u := all_odd (k:=k) (X:=Y) (m:=m) (by
        intro D t
        have z := odd_child even (h.left t)
        rw [e] at z
        rw [forward D z.2]
        exact z)
      by_cases g : m=0
      · omega
      obtain ⟨D,q,d⟩ := optimal_of_pos (show 0<R k X by omega)
      have w := odd_child u.1 (h.right (by omega) q)
      rw [forward D (by omega)] at w
      omega
    obtain ⟨D,q,d⟩ := optimal_of_pos (show 0<R k X by omega)
    have w := forward D (by omega)
    have u := even_child (h.right (by omega) q) (by omega)
    by_contra z
    obtain ⟨A,b,f⟩ := optimal_of_pos (show 0<R k Y by omega)
    have t : R k (after Y A)+1<m := by omega
    have g := ih _ (show R k (after Y A)<m by omega) _ _ rfl (h.back t A)
    have v := even_child (h.left b) (by omega)
    omega

theorem CriticalAt.height (h : CriticalAt k m X) (i : Fin n) : X i ≤ m := by
  by_contra! p
  let Y : Pos n := fun j => if j=i then m else X j
  have u : Y<X := by
    constructor
    · intro j
      by_cases e : j=i
      · subst j
        exact (show Y i=m by simp [Y]).le.trans p.le
      simp [Y,e]
    intro t
    have := t i
    simp [Y] at this
    omega
  apply h.2 Y u
  refine (preserve k X Y ?_).trans h.1
  rw [h.1]
  intro j
  by_cases e : j=i
  · subst j
    exact .inr ⟨p,by simp [Y]⟩
  exact .inl (by simp [Y,e])

end
end Critical
