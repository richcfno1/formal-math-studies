import Plane

namespace Grid

variable {n : ℕ}

def hit (n u : ℕ) (x y : ℤ) : Bool :=
  if 0 ≤ x ∧ x < n ∧ 0 ≤ y ∧ y < n then u.testBit (x.toNat*n+y.toNat) else false

def rule (s a b c d : Bool) : Bool :=
  (a && !b && !c && !d) || (!a && b && !c && !d) ||
  (!a && !b && c && !d) || (!a && !b && !c && d) ||
  (s && !a && !b && !c && !d)

def valid (n u : ℕ) : Bool :=
  (List.range n).all fun x => (List.range n).all fun y =>
    rule (hit n u x y) (hit n u (x-1) y) (hit n u (x+1) y)
      (hit n u x (y-1)) (hit n u x (y+1))

def subset (n u : ℕ) (v : V n) : Prop := hit n u (X v) (Y v)

theorem at_cell {u : ℕ} (h : valid n u) (v : V n) :
    Unique (hit n u (X v-1) (Y v)) (hit n u (X v+1) (Y v)) (hit n u (X v) (Y v-1))
      (hit n u (X v) (Y v+1)) ∨
    (subset n u v ∧ ¬ hit n u (X v-1) (Y v) ∧ ¬ hit n u (X v+1) (Y v) ∧
      ¬ hit n u (X v) (Y v-1) ∧ ¬ hit n u (X v) (Y v+1)) := by
  have p := List.all_eq_true.mp (List.all_eq_true.mp h v.1.val (List.mem_range.mpr v.1.isLt))
    v.2.val (List.mem_range.mpr v.2.isLt)
  change rule (hit n u (X v) (Y v)) (hit n u (X v-1) (Y v)) (hit n u (X v+1) (Y v))
    (hit n u (X v) (Y v-1)) (hit n u (X v) (Y v+1)) = true at p
  simp only [rule, Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at p
  unfold Unique subset
  grind

theorem single_finite {u : ℕ} (h : valid n u) {v w z : V n}
    (a : Adj v w) (b : subset n u w) (c : Adj v z) (d : subset n u z) : w=z := by
  have p := at_cell h v
  apply coords <;> grind [Adj,Step,subset,Unique]

theorem witness {u : ℕ} (h : valid n u) {v : V n} (q : ¬subset n u v) :
    ∃ a b, Step (X v) (Y v) a b ∧ hit n u a b := by
  rcases at_cell h v with (p|p|p|p)|p
  · exact ⟨X v-1,Y v,Or.inr ⟨rfl,Or.inr rfl⟩,p.1⟩
  · exact ⟨X v+1,Y v,Or.inr ⟨rfl,Or.inl rfl⟩,p.2.1⟩
  · exact ⟨X v,Y v-1,Or.inl ⟨rfl,Or.inr rfl⟩,p.2.2.1⟩
  · exact ⟨X v,Y v+1,Or.inl ⟨rfl,Or.inl rfl⟩,p.2.2.2⟩
  · exact (q p.1).elim

theorem verified {u : ℕ} (h : valid n u) : Efficient (subset n u) := by
  refine ⟨?_,fun _ _ _ _ => single_finite h⟩
  intro v hv
  obtain ⟨a,b,p,q⟩ := witness h hv
  have t : 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n := by
    unfold hit at q
    split at q
    · assumption
    · contradiction
  obtain ⟨y,j,k⟩ := vertex (n:=n) ⟨t.1,t.2.1⟩ t.2.2
  have e : Adj v y := by unfold Adj; rw [j,k]; exact p
  have g : subset n u y := by unfold subset; rw [j,k]; exact q
  exact ⟨y,⟨e,g⟩,fun _ l => single_finite h l.1 l.2 e g⟩

end Grid
