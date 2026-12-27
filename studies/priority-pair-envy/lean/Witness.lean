import Lottery

/-! A binary adversary, attaining every entry of the chosen test at once. -/
noncomputable section
namespace Priority
open Finset

def first (n : ℕ) : Ranking ℕ where
  score x := n - x
  strict x y := by grind

def target (k : ℕ) : Ranking ℕ where
  score x := if x = k then 1 else 0
  strict x y := by split <;> split <;> grind

def value (k x : ℕ) := flag (x ≤ k)

def pile (k i : ℕ) (P : Prop) : Finset ℕ := by
  classical
  exact (range (k+1)).filter fun x => (i ≤ x ∧ x < k) ∨ (x = k ∧ P)

def script (k p : ℕ) : Scene ℕ where
  initial := pile k 0 True
  A := first (k+1)
  B := target k
  other t := if t+1 = p then target k else first k

variable (k p i j : ℕ) (P : Prop)

theorem mem_pile (x : ℕ) : x ∈ pile k i P ↔ (i ≤ x ∧ x < k) ∨ (x = k ∧ P) := by
  simp only [pile,mem_filter,mem_range]
  grind

open scoped Classical

theorem pick_target : takeBest (target k) (pile k i P) = if P then {k} else ∅ := by
  classical
  ext x
  simp only [takeBest,mem_filter,mem_pile,target]
  split <;> split <;> simp_all; grind

theorem pick_first (n x : ℕ) (hn : k ≤ n) :
    x ∈ takeBest (first n) (pile k i P) ↔
      (x = i ∧ i < k) ∨ (x = k ∧ k ≤ i ∧ P ∧ k < n) := by
  simp only [takeBest,mem_filter,mem_pile,first]
  constructor
  · rintro ⟨hx,hp,h⟩
    by_cases hi : i < k
    · have ht := h i (.inl ⟨le_rfl,hi⟩)
      grind
    · grind
  · intro h
    exact ⟨by grind,by grind,fun y hy => by grind⟩

theorem rest_low : rest (first k) (pile k i P) = pile k (i+1) P := by
  ext x
  simp only [rest,mem_sdiff,mem_pile,pick_first k i P k x le_rfl]
  grind

theorem rest_A : rest (first (k+1)) (pile k i P) = pile k (i+1) (i < k ∧ P) := by
  ext x
  simp only [rest,mem_sdiff,mem_pile,pick_first k i P (k+1) x (by grind)]
  grind

theorem rest_B : rest (target k) (pile k i P) = pile k i False := by
  classical
  ext x
  simp only [rest,mem_sdiff,pick_target,mem_pile]
  split <;> simp <;> grind

theorem paid_B : pay (value k) (target k) (pile k i P) = flag P := by
  unfold pay
  rw [pick_target]
  split <;> simp_all [value,flag]

theorem paid_A : pay (value k) (first (k+1)) (pile k i P) = flag (i < k ∨ P) := by
  have h : takeBest (first (k+1)) (pile k i P) =
      if i < k then {i} else if P then {k} else ∅ := by
    classical
    ext x
    rw [pick_first _ _ _ _ _ (by grind)]
    split_ifs <;> simp <;> grind
  rw [pay,h]
  split_ifs with hi hp
  · simp [value,flag,hi,hi.le]
  · simp [value,flag,hp]
  · simp [flag,hi,hp]

theorem scripted_walk (h : k < p) (d l : ℕ) (hp : P → i < p) :
    walk (script k p) i l (pile k (i+d) P) = pile k (i+l+d) (P ∧ i+l < p) := by
  induction l with
  | zero =>
    simp only [walk,Nat.add_zero]
    rw [show (P ∧ i < p) = P from propext ⟨And.left,fun hh => ⟨hh,hp hh⟩⟩]
  | succ l ih =>
    rw [walk,ih,show (script k p).other (i+l) =
      if i+l+1 = p then target k else first k from rfl]
    split
    · rw [rest_B]
      ext x
      simp only [mem_pile]
      grind
    · rw [rest_low]
      ext x
      simp only [mem_pile]
      grind

theorem scripted_stock (h : k < p) :
    stock (script k p) i = pile k i (i < p) := by
  simpa [stock,script] using scripted_walk k p 0 True h 0 i (fun _ => by omega)

theorem scripted_A (h : k < p) (hij : i ≤ j) :
    later (script k p) (script k p).A i j = pile k (j+1) (i < k ∧ j < p) := by
  rw [later,scripted_stock _ _ _ h,show (script k p).A = first (k+1) by rfl,rest_A,
    scripted_walk k p i _ h 1 _ And.right,Nat.add_sub_of_le hij]
  ext x
  simp only [mem_pile]
  grind

theorem scripted_B (h : k < p) (hij : i ≤ j) :
    later (script k p) (script k p).B i j = pile k j False := by
  rw [later,scripted_stock _ _ _ h,show (script k p).B = target k by rfl,rest_B]
  simpa [Nat.add_sub_of_le hij] using scripted_walk k p i False h 0 (j-i) False.elim

theorem scripted_entry (L : Lottery) (C : ℝ) (h : k < p) (hij : i ≤ j) :
    entry L C (script k p) (value k) i j = row L C k p i j := by
  rw [entry,scripted_A _ _ _ _ h hij,scripted_B _ _ _ _ h hij,scripted_stock _ _ _ h,
    show (script k p).A = first (k+1) by rfl,show (script k p).B = target k by rfl,
    paid_B,paid_A,paid_B,paid_A,or_false,show (i < k ∨ i < p) = (i < p) by
      exact propext ⟨fun hh => by omega,Or.inr⟩]
  rfl

theorem scripted_envy (L : Lottery) (N : ℕ) (C : ℝ) (h : k < p) :
    envy L N C (script k p) (value k) = test L N C k p :=
  tri_congr N fun _ _ hij _ => scripted_entry _ _ _ _ _ _ h hij

theorem script_honest : Honest (script k p).A (value k) := by
  simp only [Honest,script,value,flag,first]
  constructor
  · intro x
    split <;> simp; omega
  · intro x y
    split <;> split <;> norm_num; omega

theorem necessary (L : Lottery) (N : ℕ) (C z : ℝ) (h : Fair L N C z) : Pass L N C z := by
  intro k p _ _ hkp
  rw [← scripted_envy _ _ _ _ _ hkp]
  exact h _ _ (fun x => by unfold value flag; split <;> norm_num) (script_honest k p)

theorem fair_iff (L : Lottery) (N : ℕ) {C z : ℝ} (hc : 0 ≤ C) (hz : 0 ≤ z) :
    Fair L N C z ↔ Pass L N C z := ⟨necessary L N C z,sufficient L N C hc hz⟩

end Priority
