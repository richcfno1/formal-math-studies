import Std

/-! The binary intermediate threshold. In the absence of a 7/3-power,
    the parity of double letters alternates between successive windows. -/
namespace Intermediate.Binary

private def parity (w : Nat → Fin 2) (i : Nat) : Prop :=
  w (i+1) = w (i+2) ∨ w (i+3) = w (i+4)

set_option synthInstance.maxSize 4096 in
private theorem toggle : ∀ a b c d e f g : Fin 2,
    ¬(a=b ∧ b=c) → ¬(b=c ∧ c=d) → ¬(c=d ∧ d=e) → ¬(d=e ∧ e=f) → ¬(e=f ∧ f=g) →
    ¬(b=d ∧ c=e ∧ d=f) → ¬(a=d ∧ b=e ∧ c=f ∧ d=g) →
    ((c=d ∨ e=f) ↔ ¬(b=c ∨ d=e)) := by decide

theorem odd_forces (m : Nat) (hm : 7 ≤ m) (odd : m%2=1)
    (w : Nat → Fin 2) (per : ∀ i, w (i+m) = w i) :
    ∃ i r p : Nat, r ≤ m ∧ 0 < p ∧ p ≤ r ∧
      (∀ j, j+p < r → w (i+j) = w (i+p+j)) ∧ 7*p ≤ 3*r := by
  apply Classical.byContradiction
  intro avoid
  have three (i : Nat) : ¬(w i = w (i+1) ∧ w (i+1) = w (i+2)) := by
    rintro ⟨a,b⟩
    apply avoid
    refine ⟨i,3,1,by omega,by decide,by decide,?_,by decide⟩
    intro j hj
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact a
    · exact b
  have five (i : Nat) :
      ¬(w i = w (i+2) ∧ w (i+1) = w (i+3) ∧ w (i+2) = w (i+4)) := by
    rintro ⟨a,b,c⟩
    apply avoid
    refine ⟨i,5,2,by omega,by decide,by decide,?_,by decide⟩
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
  have seven (i : Nat) :
      ¬(w i = w (i+3) ∧ w (i+1) = w (i+4) ∧
        w (i+2) = w (i+5) ∧ w (i+3) = w (i+6)) := by
    rintro ⟨a,b,c,d⟩
    apply avoid
    refine ⟨i,7,3,by omega,by decide,by decide,?_,by decide⟩
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
  have step (i : Nat) : parity w (i+1) ↔ ¬parity w i :=
    toggle _ _ _ _ _ _ _ (three i) (three (i+1)) (three (i+2)) (three (i+3))
      (three (i+4)) (five (i+1)) (seven i)
  have even (k : Nat) : parity w (2*k) ↔ parity w 0 := by
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      rw [show 2*(k+1)=2*k+1+1 by omega,step,step,Classical.not_not,ih]
  have cycle : parity w m ↔ parity w 0 := by
    unfold parity
    simp only [Nat.add_comm m,per,Nat.zero_add]
  have sw : parity w m ↔ ¬parity w 0 := by
    rw [show m=2*(m/2)+1 by omega,step,even]
  exact iff_not_self (cycle.symm.trans sw)

theorem lower : ∀ N : Nat, ∃ m : Nat, N ≤ m ∧
    ∀ w : Nat → Fin 2, (∀ i, w (i+m)=w i) →
    ∃ i r p : Nat, r ≤ m ∧ 0 < p ∧ p ≤ r ∧
      (∀ j, j+p < r → w (i+j)=w (i+p+j)) ∧ 7*p ≤ 3*r := by
  intro N
  exact ⟨2*N+7,by omega,odd_forces _ (by omega) (by omega)⟩

end Intermediate.Binary
