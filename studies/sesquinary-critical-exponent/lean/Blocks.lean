import Descent
import Mathlib.Tactic.IntervalCases
namespace SQ

def Tlocal (f : Word) (i : ℕ) : Bool :=
  let j := 2*i/3
  let b := if j%3=2 then !(f (2*j/3)) else f (2*j/3)
  if i%3=2 then !b else b

def Xlocal (f : Word) (i : ℕ) : Bool :=
  let j := i/3
  let b := if j%3=2 then !(f (2*j/3)) else f (2*j/3)
  if i%3=1 then !b else b

theorem t_local (n j : ℕ) :
    t (9*n+j) = Tlocal (fun k => t (4*n+k)) j := by
  rw [t_rule,show 2*(9*n+j)/3=6*n+2*j/3 by omega,t_rule (6*n+2*j/3)]
  rw [show (9*n+j)%3=j%3 by omega,show (6*n+2*j/3)%3=2*j/3%3 by omega,
      show 2*(6*n+2*j/3)/3=4*n+2*(2*j/3)/3 by omega]
  rfl

theorem x_local (n j : ℕ) :
    X (9*n+j) = Xlocal (fun k => t (2*n+k)) j := by
  rw [x_rule,show (9*n+j)/3=3*n+j/3 by omega,t_rule (3*n+j/3)]
  rw [show (9*n+j)%3=j%3 by omega,show (3*n+j/3)%3=j/3%3 by omega,
      show 2*(3*n+j/3)/3=2*n+2*(j/3)/3 by omega]
  rfl

theorem blocks {w : Word} {L : Word → Word} (proj : ∀ n, ∃ f, ∀ j, w (9*n+j)=L f j)
    {i p m : ℕ} (a : Agree w i p m) : ∃ f r, r ≤ 8 ∧ Agree (L f) r p m := by
  obtain ⟨f,h⟩ := proj (i/9)
  refine ⟨f,i%9,by omega,?_⟩
  intro j hj
  rw [← h,← h,show 9*(i/9)+(i%9+j)=i+j by omega,
      show 9*(i/9)+(i%9+j+p)=i+j+p by omega]
  exact a j hj

theorem t_block {i p m : ℕ} (a : Agree t i p m) : ∃ f r, r ≤ 8 ∧ Agree (Tlocal f) r p m :=
  blocks (fun n => ⟨_,t_local n⟩) a

theorem x_block {i p m : ℕ} (a : Agree X i p m) : ∃ f r, r ≤ 8 ∧ Agree (Xlocal f) r p m :=
  blocks (fun n => ⟨_,x_local n⟩) a

def Chain (w : Word) (i p : ℕ) : ℕ → Prop
  | 0 => True
  | m+1 => Chain w i p m ∧ w (i+m)=w (i+m+p)

theorem Agree.chain {w : Word} {i p m : ℕ} (a : Agree w i p m) : Chain w i p m := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨ih (a.cut (by omega)),a _ (by omega)⟩

theorem t1 {i m : ℕ} (h : Agree t i 1 m) : m ≤ 4 := by
  by_contra! bad
  obtain ⟨f,r,hr,g⟩ := t_block (h.cut (show 5 ≤ m by omega))
  have e := g.chain
  interval_cases r <;> norm_num [Chain,Tlocal] at e

theorem t2 {i m : ℕ} (h : Agree t i 2 m) : m ≤ 3 := by
  by_contra! bad
  obtain ⟨f,r,hr,g⟩ := t_block (h.cut (show 4 ≤ m by omega))
  have e := g.chain
  interval_cases r <;> norm_num [Chain,Tlocal] at e; grind

theorem t4 {i m : ℕ} (h : Agree t i 4 m) : m ≤ 5 := by
  by_contra! bad
  obtain ⟨f,r,hr,g⟩ := t_block (h.cut (show 6 ≤ m by omega))
  have e := g.chain
  interval_cases r <;> norm_num [Chain,Tlocal] at e <;> grind

theorem t5 {i m : ℕ} (h : Agree t i 5 m) : m ≤ 6 := by
  by_contra! bad
  obtain ⟨f,r,hr,g⟩ := t_block (h.cut (show 7 ≤ m by omega))
  have e := g.chain
  interval_cases r <;> norm_num [Chain,Tlocal] at e <;> grind

theorem t7 {i m : ℕ} (h : Agree t i 7 m) : m ≤ 7 := by
  by_contra! bad
  obtain ⟨f,r,hr,g⟩ := t_block (h.cut (show 8 ≤ m by omega))
  have e := g.chain
  interval_cases r <;> norm_num [Chain,Tlocal] at e <;> grind

theorem t8 {i m : ℕ} (h : Agree t i 8 m) : m ≤ 5 := by
  by_contra! bad
  obtain ⟨f,r,hr,g⟩ := t_block (h.cut (show 6 ≤ m by omega))
  have e := g.chain
  interval_cases r <;> norm_num [Chain,Tlocal] at e <;> grind

theorem x1 {i m : ℕ} (h : Agree X i 1 m) : m ≤ 1 := by
  by_contra! bad
  obtain ⟨f,r,hr,g⟩ := x_block (h.cut (show 2 ≤ m by omega))
  have e := g.chain
  interval_cases r <;> norm_num [Chain,Xlocal] at e

theorem x2 {i m : ℕ} (h : Agree X i 2 m) : m ≤ 7 := by
  by_contra! bad
  obtain ⟨f,r,hr,g⟩ := x_block (h.cut (show 8 ≤ m by omega))
  have e := g.chain
  interval_cases r <;> norm_num [Chain,Xlocal] at e

theorem x4 {i m : ℕ} (h : Agree X i 4 m) : m ≤ 5 := by
  by_contra! bad
  obtain ⟨f,r,hr,g⟩ := x_block (h.cut (show 6 ≤ m by omega))
  have e := g.chain
  interval_cases r <;> norm_num [Chain,Xlocal] at e <;> grind

theorem x5 {i m : ℕ} (h : Agree X i 5 m) : m ≤ 5 := by
  by_contra! bad
  obtain ⟨f,r,hr,g⟩ := x_block (h.cut (show 6 ≤ m by omega))
  have e := g.chain
  interval_cases r <;> norm_num [Chain,Xlocal] at e <;> grind

theorem x7 {i m : ℕ} (h : Agree X i 7 m) : m ≤ 7 := by
  by_contra! bad
  obtain ⟨f,r,hr,g⟩ := x_block (h.cut (show 8 ≤ m by omega))
  have e := g.chain
  interval_cases r <;> norm_num [Chain,Xlocal] at e <;> grind

theorem x8 {i m : ℕ} (h : Agree X i 8 m) : m ≤ 5 := by
  by_contra! bad
  obtain ⟨f,r,hr,g⟩ := x_block (h.cut (show 6 ≤ m by omega))
  have e := g.chain
  interval_cases r <;> norm_num [Chain,Xlocal] at e <;> grind

end SQ
