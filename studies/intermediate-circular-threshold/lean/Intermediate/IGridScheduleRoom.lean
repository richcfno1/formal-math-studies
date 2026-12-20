import Intermediate.IGridScheduleCount

/-!
# Space for the guards and the token alphabet

Number the odd internal groups by their order. Reserve number m/4 for
the duplicate first guard. Of the remaining groups, the first two are
levels one and two, the third supplies the correction, and the remaining
levels are consecutive. Every unused group carries two token bits.
-/
namespace IGrid.Scheduling

def capacity (m g : Nat) := (m-1)/2-g-1

structure Room (m A g : Nat) : Prop where
  wide : 16 ≤ m
  levels : 3 ≤ g
  fit : g+1 ≤ (m-1)/2
  lower : 128*A ≤ 4^g
  bits : 4*A+2 ≤ 4^(capacity m g)

private theorem leastPower (x b : Nat) (h : x ≤ 4^b) :
    ∃ g, g ≤ b ∧ x ≤ 4^g ∧ (∀ j, j < g → 4^j < x) := by
  induction b with
  | zero => exact ⟨0,Nat.le_refl _,h,by intros;omega⟩
  | succ b ih =>
    by_cases e : x ≤ 4^b
    · obtain ⟨g,hg,lo,minimal⟩ := ih e
      exact ⟨g,by omega,lo,minimal⟩
    exact ⟨b+1,Nat.le_refl _,h,fun j hj =>
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : j ≤ b)) (by omega)⟩

private theorem power_bound (b : Nat) (hb : 10 ≤ b) :
    256*(24*b+23)+128 ≤ 4^b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : 10 ≤ b
    · have h := ih e
      rw [Nat.pow_succ]
      omega
    rw [show b=9 by omega]
    decide

theorem room {m A h : Nat} (ha : 240 ≤ A) (sh : Grid.Shape m A h) :
    ∃ g, Room m A g ∧ ∀ j, j < g → 4^j < 128*A := by
  have high := sh.high
  have bound := power_bound (A/24) (by omega)
  obtain ⟨g,le,lo,minimal⟩ := leastPower (128*A) (A/24) (by omega)
  have levels : 3 ≤ g := by
    by_cases sm : g ≤ 2
    · have : 4^g ≤ 4^2 := Nat.pow_le_pow_right (by decide) sm
      omega
    omega
  refine ⟨g,⟨by omega,levels,by omega,lo,?_⟩,minimal⟩
  have up : A/24 ≤ capacity m g + 3 := by unfold capacity; omega
  have e : 4^(A/24) ≤ 4^(capacity m g)*4^3 := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) up
  omega

inductive Role where
  | always
  | guard (a : Nat)
  | correction
  | data (r : Nat)
  deriving DecidableEq

def assign (g i : Nat) : Role :=
  if i=2 then .correction
  else if i<2 then .guard (i+1)
  else if i<g then .guard i
  else .data (i-g)

def place (m i : Nat) := 2*(if i < m/4 then i else i+1)+1

def role (m g j : Nat) : Role :=
  if m ≤ j+1 ∨ j%2=0 then .always
  else if j=2*(m/4)+1 then .guard 1
  else assign g (if j/2 < m/4 then j/2 else j/2-1)

variable {m A g : Nat}

theorem placed (i : Nat) (hi : i+1 < (m-1)/2) :
    place m i < m ∧ role m g (place m i) = assign g i := by
  unfold role place
  split <;> rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  all_goals
    refine ⟨by omega,?_⟩
    congr 1
    split <;> omega

theorem guard_level (room : Room m A g) (a : Nat) (ha : 0 < a) (gt : a < g) :
    ∃ j, j < m ∧ role m g j = .guard a := by
  have fit := room.fit
  let i := if a ≤ 2 then a-1 else a
  obtain ⟨lt,eq⟩ := placed (m:=m) (g:=g) i (by unfold i; split <;> omega)
  refine ⟨place m i,lt,?_⟩
  rw [eq]
  unfold assign i
  repeat' first | split | rfl | omega | (congr 1; omega)

theorem token_role (room : Room m A g) (r : Nat) (hr : r < capacity m g) :
    ∃ j, role m g j = .data r := by
  have levels := room.levels
  have e := (placed (m:=m) (g:=g) (g+r) (by unfold capacity at hr;omega)).2
  refine ⟨place m (g+r),?_⟩
  rw [e,assign,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    show g+r-g=r by omega]

theorem guard_bounds (room : Room m A g) {j a : Nat} (e : role m g j = .guard a) :
    0 < a ∧ a < g := by
  have levels := room.levels
  unfold role assign at e
  repeat' split at e
  all_goals cases e <;> omega

theorem correction_iff (room : Room m A g) (j : Nat) : role m g j = .correction ↔ j=5 := by
  have wide := room.wide
  unfold role assign
  repeat' first | split | (simp;omega) | omega

theorem first_role (room : Room m A g) (j : Nat) (hj : j=1 ∨ j=2*(m/4)+1) :
    role m g j = .guard 1 := by
  have wide := room.wide
  rcases hj with rfl|rfl
  · rw [role,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    rfl
  rw [role,ite_eq_right (by omega),ite_eq_left rfl]

theorem second_role (room : Room m A g) : role m g 3 = .guard 2 := by
  have wide := room.wide
  rw [role,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  rfl

end IGrid.Scheduling
