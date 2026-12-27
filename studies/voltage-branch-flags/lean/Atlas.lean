import Transition
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def prepend (s : Finset V) (f : V → Finset (List V)) : Finset (List V) :=
  s.biUnion (fun x => (f x).image (List.cons x))

omit [AddCommGroup V] in
theorem prepend_mem (s : Finset V) (f : V → Finset (List V)) (x : V) (xs : List V) :
    (x :: xs) ∈ prepend s f ↔ x ∈ s ∧ xs ∈ f x := by
  simp [prepend]

omit [AddCommGroup V] in
theorem prepend_card (s : Finset V) (f : V → Finset (List V)) :
    (prepend s f).card = ∑ x ∈ s, (f x).card := by
  unfold prepend
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun _ _ =>
      Finset.card_image_of_injective _ fun _ _ h => (List.cons.inj h).2)
  · intro a _ b _ h
    apply Finset.disjoint_left.mpr
    intro xs hx hy
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, _, he⟩ := Finset.mem_image.mp hy
    exact h (List.cons.inj he.symm).1

def words [Fintype V] (H : Plane k V) : List (Test k V) → Finset (List V)
  | [] => {[]}
  | t :: ts => prepend (lot H t ts) fun x => words (adjoin H x) ts

def score [Fintype k] (B : Plane k V) (d : Plane k V → ℕ) : List (Test k V) → ℕ
  | [] => 1
  | t :: ts => weight B d t ts * score (adjoin B (anchor t.job)) t.after ts

variable [Fintype V]

theorem words_cons (H : Plane k V) (t : Test k V) (ts : List (Test k V)) (x : V) (xs : List V) :
    (x :: xs) ∈ words H (t :: ts) ↔
      x ∈ values t.job ∧ records (adjoin H x) (watch ts) t.after ∧
      xs ∈ words (adjoin H x) ts := by
  rw [words, prepend_mem, lot, Finset.mem_filter, and_assoc]

theorem words_len {H : Plane k V} {ts : List (Test k V)} {xs : List V}
    (hx : xs ∈ words H ts) : xs.length = ts.length := by
  induction ts generalizing H xs with
  | nil => simp [words] at hx; simp [hx]
  | cons t ts ih =>
    cases xs with
    | nil => simp [words, prepend] at hx
    | cons x xs => simp [ih ((words_cons _ _ _ _ _).mp hx).2.2]

def lastRecord (d : Plane k V → ℕ) : List (Test k V) → (Plane k V → ℕ)
  | [] => d
  | t :: ts => lastRecord t.after ts

theorem terminal_height (H : Plane k V) (d : Plane k V → ℕ) (ts : List (Test k V))
    (hr : records H (watch ts) d) {xs : List V} (hx : xs ∈ words H ts) :
    ht (aggregate H xs) = lastRecord d ts ⊥ := by
  induction ts generalizing H xs d with
  | nil =>
    simp [words] at hx
    simp [hx, aggregate, ordinary_height hr, lastRecord]
  | cons t ts ih =>
    cases xs with
    | nil => simp [words, prepend] at hx
    | cons x xs =>
      obtain ⟨_, h, g⟩ := (words_cons _ _ _ _ _).mp hx
      rw [aggregate, ih _ _ h g, lastRecord]

variable [Fintype k]

theorem transfer (H B : Plane k V) (d : Plane k V → ℕ) (ts : List (Test k V))
    (hn : ts.Pairwise follows) (hr : records H (watch ts) d) (ha : aligned H B ts) :
    (words H ts).card = score B d ts := by
  induction ts generalizing H B d with
  | nil => simp [words, score]
  | cons t ts ih =>
    rw [words, prepend_card, score, ← weight_count H B d t ts hr ha, ← smul_eq_mul,
      ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro x hx
    rw [lot, Finset.mem_filter] at hx
    exact ih _ _ _ (List.pairwise_cons.mp hn).2 hx.2 (advance H B t ts hn ha hx.1)

theorem trajectory_count (H : Plane k V) (ts : List (Test k V)) (hn : ts.Pairwise follows) :
    (words H ts).card = score H (signature H) ts :=
  transfer H H _ _ hn (fun _ _ => rfl) (fun _ _ _ _ => rfl)

theorem trajectory_exists (H : Plane k V) (ts : List (Test k V)) (hn : ts.Pairwise follows) :
    (∃ xs, xs ∈ words H ts) ↔ 0 < score H (signature H) ts := by
  rw [← trajectory_count H ts hn]
  exact Finset.card_pos.symm

end Ramification
