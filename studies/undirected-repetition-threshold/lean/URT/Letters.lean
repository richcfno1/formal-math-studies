import URT.Layout

namespace URT.Layout
variable {n : Nat} (g : Layout n)

/-- The two members of an active pair are separated by the letter at slot one. -/
def turn (t : Nat) : Nat := (t%n + g.count (t%n) + (g.clock.bit t).toNat)%2

def active (t b : Nat) := 2*(t%(n+1)) + (g.turn t+b)%2

def anchor (t : Nat) := 2*(n+1)+t%n

def tail (t : Nat) := 2*(n+1)+n+(if t%n=1 then 0 else 1)

def value (t a : Nat) : Nat :=
  if a = 0 then g.active t 0 else if a = 1 then anchor (n:=n) t
  else if a = 2 then g.active t 1 else tail (n:=n) t

theorem active_lt (t b : Nat) : g.active t b < 2*(n+1) := by
  have := Nat.mod_lt t (show 0 < n+1 by omega)
  unfold active; omega

theorem active_eq (t s b c : Nat) :
    g.active t b = g.active s c ↔ t%(n+1) = s%(n+1) ∧
    (g.turn t+b)%2 = (g.turn s+c)%2 := by unfold active; omega

theorem step_turn (t : Nat) (ht : t%n+1 < n) :
    (g.turn t = g.turn (t+(n+1)) ↔ g.late t) := by
  have eq : (t+(n+1))%n = t%n+1 := by
    rw [show t+(n+1) = t+1+n by omega, Nat.add_mod_right, ← Nat.mod_add_mod,
      Nat.mod_eq_of_lt ht]
  rw [turn,turn,g.clock.step t ht,eq,g.more]
  unfold late
  clear eq
  by_cases h : g.extra (t%n) <;> simp [h] <;> omega

theorem jump_turn (t r : Nat)
    (he : g.turn t = g.turn (t+n*(n+1)*r)) :
    g.clock.bit t = g.clock.bit (t+n*(n+1)*r) := by
  have h : (t+n*(n+1)*r)%n = t%n := by rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]
  unfold turn at he
  rw [h] at he
  cases e : g.clock.bit t <;> cases f : g.clock.bit (t+n*(n+1)*r) <;>
    simp [e,f] at he ⊢ <;> omega

theorem index (i : Nat) : ∃ t, g.start t ≤ i ∧ i < g.start (t+1) := by
  induction i with
  | zero =>
    have e : g.start 0 = 0 := by simp [start,count]
    have h := g.bounds 0
    exact ⟨0,by omega,by omega⟩
  | succ i ih =>
    obtain ⟨t,l,h⟩ := ih
    by_cases e : i+1 < g.start (t+1)
    · exact ⟨t,by omega,e⟩
    have := g.bounds (t+1)
    exact ⟨t+1,by omega,by omega⟩

noncomputable def word (i : Nat) : Nat :=
  let t := Classical.choose (g.index i)
  g.value t (i-g.start t)

theorem at_slot (t a : Nat) (ht : g.start t + a < g.start (t+1)) :
    g.word (g.start t + a) = g.value t a := by
  let i := g.start t+a
  let s := Classical.choose (g.index i)
  have hp : g.start s ≤ i ∧ i < g.start (s+1) := Classical.choose_spec (g.index i)
  have eq : t = s := by
    unfold i at hp
    by_cases b : t < s
    · have := g.mono (show t+1 ≤ s by omega); omega
    by_cases b' : s < t
    · have := g.mono (show s+1 ≤ t by omega); omega
    omega
  change g.value s (i-g.start s) = _
  rw [← eq, show i-g.start t=a by unfold i; omega]

theorem X (t : Nat) : g.word (g.start t) = g.active t 0 :=
  g.at_slot t 0 (by have := g.bounds t; omega)

theorem Y (t : Nat) : g.word (g.start t+2) = g.active t 1 :=
  g.at_slot t 2 (by have := g.bounds t; omega)

theorem F (t : Nat) : g.word (g.start t+1) = anchor (n:=n) t :=
  g.at_slot t 1 (by have := g.bounds t; omega)

theorem G (t : Nat) (h : g.late t) : g.word (g.start t+3) = tail (n:=n) t :=
  g.at_slot t 3 (by rw [step,ite_eq_left h]; omega)

/-- Coordinates of an arbitrary position. -/
theorem cases_at (i : Nat) : ∃ t, i = g.start t ∨ i = g.start t+1 ∨
    i = g.start t+2 ∨ (i = g.start t+3 ∧ g.late t) := by
  obtain ⟨t,l,h⟩ := g.index i
  refine ⟨t,?_⟩
  rw [step] at h
  by_cases x : g.late t <;> simp [x] at h ⊢ <;> omega

theorem bound (i : Nat) : g.word i < g.A+2 := by
  have hd := g.hd
  have hn := g.hn
  unfold A
  obtain ⟨t,h⟩ := g.cases_at i
  rcases h with rfl|rfl|rfl|⟨rfl,late⟩
  · rw [X]; have := g.active_lt t 0; omega
  · rw [F,anchor]; have := Nat.mod_lt t (show 0<n by omega); omega
  · rw [Y]; have := g.active_lt t 1; omega
  · rw [G _ _ late,tail]
    unfold Layout.late extra at late
    split <;> omega

theorem describe {i : Nat} (h : g.word i < 2*(n+1)) :
    ∃ t b, b ≤ 1 ∧ i = g.start t+2*b ∧ g.word i = g.active t b := by
  obtain ⟨t,e⟩ := g.cases_at i
  rcases e with rfl|rfl|rfl|⟨rfl,late⟩
  · exact ⟨t,0,by decide,by omega,g.X t⟩
  · rw [F,anchor] at h; omega
  · exact ⟨t,1,by decide,rfl,g.Y t⟩
  · rw [G _ _ late,tail] at h; omega

theorem fixed {i : Nat} (h : 2*(n+1) ≤ g.word i) :
    ∃ t, i = g.start t+1 ∨ (i = g.start t+3 ∧ g.late t) := by
  obtain ⟨t,e⟩ := g.cases_at i
  refine ⟨t,?_⟩
  rcases e with rfl|rfl|rfl|⟨rfl,late⟩
  · rw [X] at h; have := g.active_lt t 0; omega
  · exact .inl rfl
  · rw [Y] at h; have := g.active_lt t 1; omega
  · exact .inr ⟨rfl,late⟩

end URT.Layout
