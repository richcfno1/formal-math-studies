import Width

namespace Minimum
abbrev Word := List ℕ

/-- Parikh coordinate in the interval [i, i+l). -/
def freq (v : Word) (i l : Nat) (x : ℕ) :=
  ((v.drop i).take l).count x

/-- k consecutive nonempty blocks of width p, all permutations of the first. -/
def Run (v : Word) (k i p : Nat) : Prop :=
  0 < p ∧ i + k*p ≤ v.length ∧
  ∀ t, t < k → ∀ x, freq v (i+t*p) p x = freq v i p x

/-- Equivalent cumulative condition, useful for comparing different completions. -/
theorem cumulative {v : Word} {k i p : Nat} :
    Run v k i p ↔ 0 < p ∧ i+k*p ≤ v.length ∧
      ∀ t, t ≤ k → ∀ x, freq v i (t*p) x = t * freq v i p x := by
  have step (t : Nat) (x : ℕ) :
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
def Completion (w : Word) (k : Nat) (x : ℕ) (p : Nat) : Prop :=
  Run (x :: w.reverse) k 0 p

def Free (w : Word) (k : Nat) : Prop := ∀ i p, ¬Run w.reverse k i p


/-- Alphabet is exactly 1,...,n and no abelian k-power occurs.
Every one-letter right extension ends in an abelian k-power. -/
def Crucial (w : Word) (k n : ℕ) : Prop :=
  (∀ x, x ∈ w ↔ 1≤x ∧ x≤n) ∧
  (∀ i p, ¬Run w k i p) ∧
  (∀ x, 1≤x → x≤n → ∃ p i, i+k*p=w.length+1 ∧ Run (w++[x]) k i p)

def Target (k n : ℕ) := k*k*(n-1)-k-1

def Attained (k n : ℕ) : Prop :=
  (∃ w, Crucial w k n ∧ w.length=Target k n) ∧
  (∀ w, Crucial w k n → Target k n ≤ w.length)

def Conjecture : Prop :=
  ∀ k, 4≤k → ∃ n₀, ∀ n, n₀≤n → Attained k n

variable {k p i : ℕ} {w : Word} {x : ℕ}

theorem run_iff_permutations : Run w k i p ↔
    0<p ∧ i+k*p≤w.length ∧ ∀ t, t<k →
      ((w.drop (i+t*p)).take p).Perm ((w.drop i).take p) := by
  simp only [Run,freq,List.perm_iff_count]

theorem freq_reverse (h : i+p ≤ w.length) (a : ℕ) :
    freq w.reverse i p a = freq w (w.length-i-p) p a := by
  unfold freq
  rw [List.drop_reverse, List.take_reverse, List.count_reverse, List.length_take,
    Nat.min_eq_left (by omega), List.drop_take, show w.length-i-(w.length-i-p) = p by omega]

theorem Run.rev (h : Run w k i p) : Run w.reverse k (w.length-(i+k*p)) p := by
  obtain ⟨hp,hlen,he⟩ := h
  refine ⟨hp, by rw [List.length_reverse]; omega, ?_⟩
  have block (t : Nat) (ht : t < k) (a : ℕ) :
      freq w.reverse (w.length-(i+k*p)+t*p) p a = freq w i p a := by
    have le := Nat.mul_le_mul_right p (show t+1 ≤ k by omega)
    rw [Nat.succ_mul] at le
    rw [freq_reverse (by omega), ← he (k-(t+1)) (by omega) a,
      Nat.sub_mul, Nat.succ_mul]
    congr 1
    omega
  intro t ht a
  have f := block 0 (by omega) a
  rw [Nat.zero_mul, Nat.add_zero] at f
  exact (block t ht a).trans f.symm

theorem free_forward : Free w k ↔ ∀ i p, ¬ Run w k i p := by
  constructor
  · exact fun h _ _ g => h _ _ g.rev
  · intro h u q g
    have m := g.rev
    rw [List.reverse_reverse] at m
    exact h _ _ m

theorem completion_forward : Completion w k x p ↔
    ∃ i, i + k*p = w.length + 1 ∧ Run (w ++ [x]) k i p := by
  constructor
  · intro h
    have le := h.2.1
    simp at le
    have m := Run.rev h
    simp only [List.reverse_cons, List.reverse_reverse, List.length_cons,
      List.length_reverse] at m
    exact ⟨_, by omega, m⟩
  · rintro ⟨j,hj,h⟩
    have m := h.rev
    simpa [Completion,hj] using m

theorem freq_mono (v : Word) (x : ℕ) {a b : Nat} (h : a ≤ b) :
    freq v 0 a x ≤ freq v 0 b x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold freq
  rw [List.take_add, List.count_append]
  omega

end Minimum
