import Std

namespace Crucial
abbrev Word (n : Nat) := List (Fin n)
variable {n : Nat}

/-- Parikh coordinate in the interval [i, i+l). -/
def freq (v : Word n) (i l : Nat) (x : Fin n) :=
  ((v.drop i).take l).count x

/-- k consecutive nonempty blocks of width p, all permutations of the first. -/
def Run (v : Word n) (k i p : Nat) : Prop :=
  0 < p ∧ i + k*p ≤ v.length ∧
  ∀ t, t < k → ∀ x, freq v (i+t*p) p x = freq v i p x

/-- Equivalent cumulative condition, useful for comparing different completions. -/
theorem cumulative {v : Word n} {k i p : Nat} :
    Run v k i p ↔ 0 < p ∧ i+k*p ≤ v.length ∧
      ∀ t, t ≤ k → ∀ x, freq v i (t*p) x = t * freq v i p x := by
  have step (t : Nat) (x : Fin n) :
      freq v i ((t+1)*p) x = freq v i (t*p) x + freq v (i+t*p) p x := by
    unfold freq
    rw [Nat.succ_mul, List.take_add, List.drop_drop, List.count_append]
  constructor
  · rintro ⟨hp,hlen,h⟩
    refine ⟨hp,hlen,?_⟩
    intro t ht x
    induction t with
    | zero => simp [freq]
    | succ t ih =>
      rw [step, ih (by omega), h t (by omega), Nat.succ_mul]
  · rintro ⟨hp,hlen,h⟩
    refine ⟨hp,hlen,?_⟩
    intro t ht x
    have g := h (t+1) ht x
    rw [step, h _ (by omega), Nat.succ_mul] at g
    exact Nat.add_left_cancel g

/-- We read from right to left. Appending x becomes prepending x. -/
def Completion (w : Word n) (k : Nat) (x : Fin n) (p : Nat) : Prop :=
  Run (x :: w.reverse) k 0 p

def Free (w : Word n) (k : Nat) : Prop := ∀ i p, ¬Run w.reverse k i p

def Weak (w : Word n) (k : Nat) : Prop :=
  ∀ x, x ∈ w ∧ ∃ p, Completion w k x p

def Strong (w : Word n) (k : Nat) : Prop := Weak w k ∧ Free w k

def Least (w : Word n) (k : Nat) (x : Fin n) (p : Nat) : Prop :=
  Completion w k x p ∧ ∀ q, Completion w k x q → p ≤ q

def Rare (w : Word n) (k : Nat) (x : Fin n) : Prop := w.count x < k*k

/-- Four letters in completion order, the first three below the frequency cutoff.
We do not assume that the completions are minimal or that the last is maximal. -/
structure Chain (w : Word n) (k : Nat) (L : Fin 4 → Fin n) (p : Fin 4 → Nat) : Prop where
  inj : ∀ i j, L i = L j → i = j
  strict : ∀ i j, i < j → p i < p j
  done : ∀ i, Completion w k (L i) (p i)
  rare : ∀ i, i < 3 → Rare w k (L i)

/-- The final letter has the longest minimal completion. -/
def Failure (w : Word n) (k : Nat) : Prop :=
  ∃ L p, Chain w k L p ∧ (∀ i, Least w k (L i) (p i)) ∧
    ∀ x, ∃ q, Least w k x q ∧ q ≤ p 3

def Journal (regular : Bool) : Prop :=
  ∀ (k : Nat), 2 ≤ k → ∀ (n : Nat) (w : Word n),
    (if regular then Strong w k else Weak w k) → ¬ Failure w k

theorem freq_mono (v : Word n) (x : Fin n) {a b : Nat} (h : a ≤ b) :
    freq v 0 a x ≤ freq v 0 b x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold freq
  rw [List.take_add, List.count_append]
  omega

def mult (w : Word n) (L : Fin 4 → Fin n) (p : Fin 4 → Nat)
    (i j : Fin 4) : Nat := freq (L i :: w.reverse) 0 (p i) (L j)

def delta (i j : Fin 4) : Nat := if i = j then 1 else 0

variable {w : Word n} {k : Nat} {L : Fin 4 → Fin n} {p : Fin 4 → Nat}

theorem Chain.tally (h : Chain w k L p) (i j : Fin 4) {t : Nat}
    (ht : 0 < t) (hu : t ≤ k) :
    freq w.reverse 0 (t*p i - 1) (L j) + delta i j = t * mult w L p i j := by
  have H := cumulative.mp (h.done i)
  have g := H.2.2 t hu (L j)
  have pos := Nat.mul_pos ht H.1
  unfold mult freq
  unfold freq at g
  simp only [List.drop_zero] at g ⊢
  conv at g =>
    lhs
    rw [← Nat.sub_add_cancel (show 1 ≤ t*p i by omega)]
  have e : (L i == L j) = true ↔ i = j := by
    rw [beq_iff_eq]
    exact ⟨h.inj i j, fun h' => congrArg L h'⟩
  simpa only [List.take_succ_cons, List.count_cons, e, delta] using g

theorem Chain.diagonal (h : Chain w k L p) (hk : 2 ≤ k) (i : Fin 4) :
    0 < mult w L p i i := by
  have H := h.tally i i (t:=1) (by decide) (by omega)
  simp [delta] at H
  omega

theorem Chain.ordered (h : Chain w k L p) (hk : 2 ≤ k) (i j r : Fin 4)
    (hij : i < j) :
    mult w L p i r + delta j r ≤ mult w L p j r := by
  have g := freq_mono w.reverse (L r)
    (a:=k*p i-1) (b:=k*p j-1)
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.le_of_lt (h.strict i j hij))) _)
  have a := h.tally i r (t:=k) (by omega) (by omega)
  have b := h.tally j r (t:=k) (by omega) (by omega)
  apply Classical.byContradiction
  intro hn
  unfold delta at a b hn
  split at hn <;> rename_i er
  · subst r
    simp [show i ≠ j by omega] at a b
    have f := Nat.mul_le_mul_left k (show mult w L p j j ≤ mult w L p i j by omega)
    omega
  · have f := Nat.mul_le_mul_left k (show mult w L p j r + 1 ≤ mult w L p i r by omega)
    rw [Nat.mul_add, Nat.mul_one] at f
    split at a <;> split at b <;> omega

theorem Chain.total (h : Chain w k L p) (hk : 2 ≤ k) (j : Fin 4) :
    k * mult w L p 3 j ≤ w.count (L j) + delta 3 j := by
  have a := h.tally 3 j (t:=k) (by omega) (by omega)
  have g := freq_mono w.reverse (L j)
    (a:=k*p 3-1) (b:=w.reverse.length) (by
      have t := (h.done 3).2.1
      simp at t ⊢
      omega)
  rw [← a]
  apply Nat.add_le_add_right
  unfold freq at g
  rw [List.drop_zero, List.take_of_length_le (Nat.le_refl _), List.count_reverse] at g
  exact g

theorem Chain.cap (h : Chain w k L p) (hk : 2 ≤ k) (j : Fin 4) (hj : j < 3) :
    mult w L p 3 j < k := by
  have g := h.total hk j
  simp [delta, show (3 : Fin 4) ≠ j by omega] at g
  have r := h.rare _ hj
  unfold Rare at r
  apply Classical.byContradiction
  intro hn
  have t := Nat.mul_le_mul_left k (show k ≤ mult w L p 3 j by omega)
  omega

end Crucial
