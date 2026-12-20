import Edges
namespace Nonchalant
open List

/-- Python index p means exactly p letters precede the inserted letter. -/
def ins (w : Word) (p : Nat) (a : Letter) := w.take p ++ a :: w.drop p

def Allowed (w : Word) (p : Nat) (a : Letter) := p ≤ w.length ∧ SF (ins w p a)

def Internal (w v : Word) :=
  ∃ p a, 0<p ∧ p<w.length ∧ Allowed w p a ∧ v=ins w p a

def Extension (w v : Word) :=
  ∃ p a, Allowed w p a ∧ v=ins w p a

/-- Different output words, not just a count of gaps. -/
def AtLeast (P : Word → Prop) (m : Nat) :=
  ∃ ws : List Word, ws.Nodup ∧ m≤ws.length ∧ ∀ v∈ws, P v

/-- Rightmost successful position. Ties go to the smallest successful letter. -/
def Greedy (w v : Word) :=
  ∃ p a, Allowed w p a ∧ v=ins w p a ∧
    ∀ q b, Allowed w q b → q≤p ∧ (q=p → a≤b)

def InfiniteRun (w : Word) :=
  ∃ s : Nat → Word, s 0=w ∧ ∀ i, Greedy (s i) (s (i+1))

inductive Stops : Nat → Word → Prop
  | halt {w} : (∀ q b, ¬Allowed w q b) → Stops 0 w
  | step {w v m} : Greedy w v → Stops m v → Stops (m+1) w

def Conjecture11 : Prop := ∀ w : Word, SF w → AtLeast (Internal w) 3 → InfiniteRun w

/-- Fixed positive rational slope c/d with an eventual linear lower bound. -/
def Conjecture10 : Prop := ∃ c d N : Nat, 0<c ∧ 0<d ∧ ∀ n≥N,
  ∃ (w : Word) (m : Nat), w.length=n ∧ SF w ∧ AtLeast (Extension w) m ∧ c*n≤d*m

theorem Greedy.unique {w v u : Word} (g : Greedy w v) (h : Greedy w u) : v=u := by
  obtain ⟨p,a,t,rfl,f⟩ := g
  obtain ⟨q,b,s,rfl,d⟩ := h
  have e := Nat.le_antisymm (d p a t).1 (f q b s).1
  subst q
  rw [Fin.le_antisymm ((f p b s).2 rfl) ((d p a t).2 rfl)]

theorem Stops.finite {n : Nat} {w : Word} (p : Stops n w) : ¬InfiniteRun w := by
  induction p with
  | halt h =>
    rintro ⟨s,rfl,g⟩
    obtain ⟨q,b,t,_⟩ := g 0
    exact h q b t
  | step f _ ih =>
    rintro ⟨s,rfl,g⟩
    exact ih ⟨fun i => s (i+1), (g 0).unique f, fun i => g (i+1)⟩

theorem insert_left (u v : Word) {p : Nat} (l : p≤u.length) (a : Letter) :
    ins (u++v) p a=ins u p a++v := by
  simp only [ins,take_append_of_le_length l,drop_append_of_le_length l,append_assoc,
    cons_append]

theorem insert_right (u v : Word) (p : Nat) (a : Letter) :
    ins (u++v) (u.length+p) a=u++ins v p a := by
  simp [ins,take_append,drop_append,append_assoc,take_of_length_le (show u.length≤u.length+p by omega),
    drop_eq_nil_of_le (show u.length≤u.length+p by omega)]

theorem Allowed.left {u v : Word} {q : Nat} {b : Letter} (h : Allowed (u++v) q b)
    (l : q≤u.length) : Allowed u q b := by
  obtain ⟨_,g⟩ := h
  rw [insert_left _ _ l] at g
  exact ⟨l,g.part ⟨[],v,rfl⟩⟩

theorem Allowed.right {u v : Word} {q : Nat} {b : Letter} (h : Allowed (u++v) q b)
    (l : u.length≤q) : Allowed v (q-u.length) b := by
  obtain ⟨z,g⟩ := h
  rw [length_append] at z
  have e := insert_right u v (q-u.length) b
  rw [Nat.add_sub_of_le l] at e
  rw [e] at g
  exact ⟨by omega,g.part ⟨u,[],append_nil _⟩⟩
end Nonchalant
