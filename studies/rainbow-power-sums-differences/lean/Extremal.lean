import Ansaldi

noncomputable section
namespace Rainbow
open scoped Classical
open Function


theorem too_many {m r : ℕ} (h : cap m < r) : A m r = 0 ∧ B m r = 0 := by
  have : IsEmpty (Word m r) :=
    ⟨fun v => h.not_ge (cap_bound v.edge v.full)⟩
  have he : Fintype.card (Word m r) = 0 := Fintype.card_eq_zero
  rw [word_count] at he
  omega

theorem top_even (j : ℕ) :
    A (2*j) (j+1) = (j+1).factorial ∧
    B (2*j) (j+1) = 2*j * (j+1).factorial := by
  induction j with
  | zero => rw [initial_closed,initial_open];decide
  | succ j ih =>
    have hu := too_many (show cap (2*j) < j+1+1 by unfold cap;omega)
    rw [show 2*(j+1)=2*j+1+1 by omega,step_closed,step_open (2*j+1),step_closed,step_open,step_closed,
      hu.1,hu.2,ih.1,ih.2,Nat.factorial_succ (j+1)]
    constructor <;> ring

theorem top_odd (j : ℕ) :
    A (2*j+1) (j+2) = 0 ∧
    B (2*j+1) (j+2) = (j+2).factorial := by
  have hu := too_many (show cap (2*j) < j+2 by unfold cap;omega)
  rw [show j+2=j+1+1 by omega,step_closed,step_open,hu.1,hu.2,(top_even j).1,
    Nat.factorial_succ (j+1)]
  constructor <;> ring

theorem top_sum (m : ℕ) :
    A m (cap m) + B m (cap m) = (cap m).factorial * (if m%2=0 then m+1 else 1) := by
  rcases (show m=2*(m/2) ∨ m=2*(m/2)+1 by omega) with he|he
  · generalize m/2=j at *
    subst m
    rw [show cap (2*j) = j+1 by unfold cap;omega,(top_even j).1,(top_even j).2,
      ite_eq_left (by omega)]
    ring
  generalize m/2=j at *
  subst m
  rw [show cap (2*j+1) = j+2 by unfold cap;omega,(top_odd j).1,(top_odd j).2,
    ite_eq_right (by omega),zero_add,mul_one]

theorem extremal {n : ℕ} [NeZero n] (hn : 7 ≤ n) :
    Fintype.card (Colourings n (cap (last n))) =
      (cap (last n)).factorial * (if last n%2=0 then last n+1 else 1) := by
  have : Fact (1<n) := ⟨by omega⟩
  rw [count_plus (by unfold cap last;omega),top_sum]

theorem extremal_power {p k : ℕ} [Fact (Nat.Prime p)]
    (hp : 7 ≤ p) (hk : 2 ≤ k) (hd : p-1 ∣ k) :
    Fintype.card (Exact (powerPlus p k) (cap (last p))) =
      (cap (last p)).factorial * (if last p%2=0 then last p+1 else 1) := by
  rw [(power_eq (by omega : 0<k) hd).2]
  exact extremal hp

end Rainbow
