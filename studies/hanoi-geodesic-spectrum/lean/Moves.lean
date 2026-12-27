import Pegs

/-!
Legal Hanoi moves and finite walks. The two indices following the endpoints
record total cost and the number of moves of the largest disc present.
-/

namespace DiskMetric

/-- A move either changes a smaller disc, or changes the largest disc
while all smaller discs are on the unique remaining peg. -/
def Move : (l : List ℕ) → State l → State l → ℕ → ℕ → Prop
  | [], _, _, _, _ => False
  | w :: l, (p,x), (q,y), c, k =>
    (p = q ∧ k = 0 ∧ ∃ j, Move l x y c j) ∨
    (p ≠ q ∧ k = 1 ∧ c = w ∧ x = tower l (third p q) ∧ y = x)

/-- Arbitrary finite legal sequences, with repetitions allowed. -/
inductive Walk (l : List ℕ) : State l → State l → ℕ → ℕ → Prop
  | nil (x : State l) : Walk l x x 0 0
  | cons {x y z : State l} {a b i j : ℕ} :
    Move l x y a i → Walk l y z b j → Walk l x z (a+b) (i+j)

/-- The comparison includes competitors with any number of largest-disc moves. -/
def Optimal (l : List ℕ) (x y : State l) (c k : ℕ) :=
  Walk l x y c k ∧ ∀ d j, Walk l x y d j → c ≤ d

variable {l : List ℕ} {x y z : State l} {a b i j w : ℕ} {p q : Peg}

theorem third_swap (p q : Peg) : third p q = third q p := by
  fin_cases p <;> fin_cases q <;> decide

theorem third_left (h : p ≠ q) : p ≠ third p q := by
  fin_cases p <;> fin_cases q <;> first | decide | exact (h rfl).elim

theorem third_right (h : p ≠ q) : third p q ≠ q := by
  rw [third_swap]
  exact (third_left h.symm).symm

theorem move_symm (h : Move l x y a i) : Move l y x a i := by
  induction l generalizing a i with
  | nil => contradiction
  | cons w l ih =>
    obtain ⟨p,x⟩ := x
    obtain ⟨q,y⟩ := y
    rw [Move] at h ⊢
    rcases h with ⟨hp,hi,j,hj⟩ | ⟨hp,hi,hc,hx,hy⟩
    · exact Or.inl ⟨hp.symm,hi,j,ih hj⟩
    · exact Or.inr ⟨hp.symm,hi,hc,by rw [hy,hx,third_swap],hy.symm⟩

theorem single (h : Move l x y a i) : Walk l x y a i :=
  Walk.cons h (Walk.nil y)

theorem concat (h : Walk l x y a i) (k : Walk l y z b j) : Walk l x z (a+b) (i+j) := by
  induction h with
  | nil => simpa using k
  | cons e _ ih =>
    rw [Nat.add_assoc,Nat.add_assoc]
    exact Walk.cons e (ih k)

theorem reverse_walk (h : Walk l x y a i) : Walk l y x a i := by
  induction h with
  | nil => exact Walk.nil _
  | @cons _ _ _ a b i j e _ ih =>
    rw [Nat.add_comm a b, Nat.add_comm i j]
    exact concat ih (single (move_symm e))

theorem lift_walk (w : ℕ) (p : Peg) (h : Walk l x y a i) :
    Walk (w :: l) (p,x) (p,y) a 0 := by
  induction h with
  | nil => exact Walk.nil _
  | cons e _ ih =>
    refine Walk.cons (i := 0) ?_ ih
    rw [Move]
    exact Or.inl ⟨rfl,rfl,_,e⟩

theorem switch (w : ℕ) (l : List ℕ) (h : p ≠ q) :
    Walk (w :: l) (p,tower l (third p q)) (q,tower l (third p q)) w 1 := by
  apply single
  rw [Move]
  exact Or.inr ⟨h,rfl,rfl,rfl,rfl⟩

/-- Deleting the largest disc subtracts exactly its own move costs. -/
theorem project_walk {X Y : State (w :: l)} (h : Walk (w :: l) X Y a i) :
    ∃ b j, Walk l X.2 Y.2 b j ∧ a = b + i*w := by
  induction h with
  | nil => exact ⟨0,0,Walk.nil _,by simp⟩
  | @cons X Y Z c d u v step _ ih =>
    obtain ⟨p,x⟩ := X
    obtain ⟨q,y⟩ := Y
    obtain ⟨b,j,hb,hd⟩ := ih
    rw [Move] at step
    rcases step with ⟨_,rfl,k,hk⟩ | ⟨_,rfl,rfl,_,rfl⟩
    · exact ⟨_,_,Walk.cons hk hb,by simp [hd,Nat.add_assoc]⟩
    · exact ⟨_,_,hb,by rw [Nat.add_mul,one_mul]; omega⟩

/-- Split just before and just after the first move of the largest disc.
The initial part contains only smaller moves and is recorded on the suffix. -/
theorem first_exit {X Y : State (w :: l)} (h : Walk (w :: l) X Y a i) (hn : X.1 ≠ Y.1) :
    ∃ q : Peg, X.1 ≠ q ∧ ∃ b c j k,
      Walk l X.2 (tower l (third X.1 q)) b j ∧
      Walk (w :: l) (q,tower l (third X.1 q)) Y c k ∧
      a = b + w + c ∧ i = 1 + k := by
  induction h with
  | nil => exact (hn rfl).elim
  | @cons X Y Z c d u v step rest ih =>
    obtain ⟨p,x⟩ := X
    obtain ⟨q,y⟩ := Y
    rw [Move] at step
    rcases step with ⟨rfl,rfl,j,hj⟩ | ⟨hne,rfl,rfl,hx,hy⟩
    · obtain ⟨r,hr,b,e,k,t,hb,he,hd,hv⟩ := ih hn
      exact ⟨r,hr,_,_,_,_,Walk.cons hj hb,he,by omega,by omega⟩
    · subst y
      subst x
      exact ⟨q,hne,0,d,0,v,Walk.nil _,rest,by omega,rfl⟩

end DiskMetric
