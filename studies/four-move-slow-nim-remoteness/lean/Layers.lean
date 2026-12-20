import Rules

namespace Slow

/-- The iterated complement of the existential predecessor, starting at the full set. -/
def layer (k : Nat) : Nat → List Nat → Prop
  | 0, _ => True
  | d+1, x => ∀ y, Move k x y → ¬layer k d y

def evenSeen (k r : Nat) (x : List Nat) := 0 < r ∧ layer k (2*r-1) x
def oddFree (k r : Nat) (x : List Nat) := layer k (2*r) x

variable {x y z : List Nat} {k m d r : Nat}

theorem even_rule : evenSeen k (r+1) x ↔ ∀ y, Move k x y → ¬oddFree k r y := by
  simp only [evenSeen,oddFree,show 2*(r+1)-1=2*r+1 by omega, layer,
    Nat.succ_pos, true_and]

theorem free_rule : oddFree k r x ↔ ∀ y, Move k x y → ¬evenSeen k r y := by
  cases r with
  | zero => simp [oddFree,evenSeen,layer]
  | succ r =>
    rw [oddFree,show 2*(r+1)=2*r+1+1 by omega, layer]
    simp [evenSeen,show 2*(r+1)-1=2*r+1 by omega]

theorem separation (h : evenSeen k r x) : oddFree k r x := by
  induction r generalizing x with
  | zero => exact (Nat.lt_irrefl _ h.1).elim
  | succ r ih =>
    have b : ∀ z, evenSeen k (r+1) z → oddFree k r z :=
      fun _ e => free_rule.mpr fun y l t => even_rule.mp e y l (ih t)
    exact free_rule.mpr fun y l t => even_rule.mp h y l (b _ t)

theorem bridge (h : evenSeen k (r+1) x) : oddFree k r x :=
  free_rule.mpr fun y l t => even_rule.mp h y l (separation t)

theorem expanding (h : evenSeen k r x) : evenSeen k (r+1) x := by
  induction r generalizing x with
  | zero => exact (Nat.lt_irrefl _ h.1).elim
  | succ r ih =>
    exact even_rule.mpr fun y l t =>
      even_rule.mp h y l (free_rule.mpr fun z e q => free_rule.mp t z e (ih q))

theorem shrinking (h : oddFree k (r+1) x) : oddFree k r x :=
  free_rule.mpr fun y l t => free_rule.mp h y l (expanding t)

theorem sinks
    (ih : ∀ x, live k r x ↔ oddFree k r x ∧ ¬evenSeen k r x) :
    sink k r x ↔ evenSeen k (r+1) x ∧ ¬evenSeen k r x := by
  constructor
  · rintro ⟨l,t⟩
    have i := (ih _).mp l
    exact ⟨even_rule.mpr fun y m f => t y m ((ih y).mpr ⟨f,free_rule.mp i.1 y m⟩),i.2⟩
  · rintro ⟨s,t⟩
    exact ⟨(ih _).mpr ⟨bridge s,t⟩,fun y e l => even_rule.mp s y e ((ih _).mp l).1⟩

theorem predecessors
    (ih : ∀ x, live k r x ↔ oddFree k r x ∧ ¬evenSeen k r x) :
    prior k r x ↔ oddFree k r x ∧ ¬oddFree k (r+1) x := by
  constructor
  · rintro ⟨l,y,m,t⟩
    exact ⟨((ih _).mp l).1, fun f => free_rule.mp f y m ((sinks ih).mp t).1⟩
  · rintro ⟨f,t⟩
    rw [free_rule] at t
    push Not at t
    obtain ⟨y,m,u⟩ := t
    have a : ¬ evenSeen k r x :=
      fun h => even_rule.mp (expanding h) y m (bridge u)
    exact ⟨(ih _).mpr ⟨f,a⟩,y,m,(sinks ih).mpr ⟨u,free_rule.mp f y m⟩⟩

theorem survival (x : List Nat) : live k r x ↔ oddFree k r x ∧ ¬evenSeen k r x := by
  induction r generalizing x with
  | zero => simp [live,evenSeen,oddFree,layer]
  | succ r ih =>
    rw [round_rule,ih,sinks ih,predecessors ih]
    constructor
    · rintro ⟨⟨f,g⟩,a,b⟩
      exact ⟨by by_contra e;exact b ⟨f,e⟩,fun u => a ⟨u,g⟩⟩
    · rintro ⟨f,g⟩
      exact ⟨⟨shrinking f,fun u => g (expanding u)⟩,fun u => g u.1,fun t => t.2 f⟩

theorem even_rank : remoteness k x = 2*r ↔ evenSeen k (r+1) x ∧ ¬evenSeen k r x := by
  rw [labelled,Smith,ite_eq_left (by omega),show 2*r/2=r by omega]
  exact sinks survival

theorem odd_rank : remoteness k x = 2*r+1 ↔ oddFree k r x ∧ ¬oddFree k (r+1) x := by
  rw [labelled,Smith,ite_eq_right (by omega),show (2*r+1)/2=r by omega]
  exact predecessors survival

theorem descend (h : remoteness k x = m+1) :
    ∃ y, Move k x y ∧ remoteness k y = m := by
  rcases Nat.mod_two_eq_zero_or_one m with p|p
  · let r := m/2
    rw [show m=2*r by dsimp [r];omega,odd_rank] at h
    obtain ⟨f,g⟩ := h
    rw [free_rule] at g
    push Not at g
    obtain ⟨y,mv,u⟩ := g
    exact ⟨y,mv,by rw [show m=2*r by dsimp [r];omega,even_rank]; exact ⟨u,free_rule.mp f y mv⟩⟩
  · let r := m/2
    rw [show m+1=2*(r+1) by dsimp [r];omega,even_rank] at h
    obtain ⟨f,g⟩ := h
    rw [even_rule] at g
    push Not at g
    obtain ⟨y,mv,u⟩ := g
    exact ⟨y,mv,by rw [show m=2*r+1 by dsimp [r];omega,odd_rank]; exact ⟨u,even_rule.mp f y mv⟩⟩

theorem budget (h : remoteness k x = m) : k*m ≤ x.sum := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    obtain ⟨y,l,t⟩ := descend h
    rw [← l.2.spend,Nat.mul_succ]
    exact Nat.add_le_add_right (ih t) _

end Slow
