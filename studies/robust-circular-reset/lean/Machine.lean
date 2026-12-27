import Init

/-!
  The forward machine uses residues of integers modulo d+1.
  The two backward thresholds count preimages without tracking subsets.
-/

namespace Circular

inductive Cmd where
  | a | b
  deriving DecidableEq, Repr

open Cmd
abbrev Word := List Cmd

/-- Rotate or send the last state to zero. Inputs are reduced at every step. -/
def step (d : Nat) (c : Cmd) (i : Int) : Int :=
  match c with
  | a => (i + 1) % (↑d + 1)
  | b => if i % (↑d + 1) = ↑d then 0 else i % (↑d + 1)

def run (d : Nat) : Word → Int → Int
  | [], i => i
  | c :: w, i => run d w (step d c i)

def Reset (d : Nat) (w : Word) : Prop :=
  ∀ i : Int, 0 ≤ i → i ≤ ↑d → run d w i = 0

/-- Either no command or one literal position can be omitted. -/
def Robust (d : Nat) (w : Word) : Prop :=
  Reset d w ∧ ∀ (p : Word) (c : Cmd) (q : Word), w = p ++ c :: q → Reset d (p ++ q)

/-- Increasing, degree-one lift of a letter to the integer line. -/
def liftStep (d : Nat) (c : Cmd) (i : Int) : Int :=
  match c with
  | a => i + 1
  | b => if i % (↑d + 1) = ↑d then i + 1 else i

def forward (d : Nat) : Word → Int → Int
  | [], i => i
  | c :: w, i => forward d w (liftStep d c i)

theorem step_mod (d : Nat) (c : Cmd) (i : Int) :
    step d c (i % (↑d + 1)) = liftStep d c i % (↑d + 1) := by
  cases c with
  | a => exact Int.emod_add_emod _ _ _
  | b =>
    simp only [step, liftStep, Int.emod_emod]
    split
    · rename_i h
      rw [← Int.emod_add_emod, h, Int.emod_self]
    · rfl

theorem run_mod (d : Nat) (w : Word) (i : Int) :
    run d w (i % (↑d + 1)) = forward d w i % (↑d + 1) := by
  induction w generalizing i with
  | nil => rfl
  | cons c w ih => rw [run, step_mod, ih, forward]

/-- A threshold t denotes the final half-line i ≤ -t. -/
def back (d : Nat) (c : Cmd) (t : Nat) : Nat :=
  match c with
  | a => t + 1
  | b => if t % (d + 1) = 1 then t + 1 else t

def boundary (d : Nat) : Word → Nat → Nat
  | [], t => t
  | c :: w, t => back d c (boundary d w t)

theorem last_residue {d : Nat} (hd : 2 ≤ d) (t : Nat) :
    (-(t : Int)) % (↑d + 1) = ↑d ↔ t % (d + 1) = 1 := by
  have h : ((t % (d+1) : Nat) : Int) = (t : Int) % (↑d + 1) := by
    rw [Int.natCast_emod]
    rfl
  simp only [Int.neg_emod, Int.dvd_iff_emod_eq_zero]
  have h' : ((↑d + 1 : Int).natAbs : Int) = ↑d + 1 := by omega
  rw [h']
  split <;> omega

theorem adjoint_letter {d : Nat} (hd : 2 ≤ d) (c : Cmd) (t : Nat) (i : Int) :
    liftStep d c i ≤ -↑t ↔ i ≤ -(back d c t : Int) := by
  cases c with
  | a => simp only [liftStep, back]; omega
  | b =>
    by_cases h : i = -↑t
    · subst i
      simp only [liftStep, back, last_residue hd]
      split <;> omega
    · simp only [liftStep, back]
      split <;> split <;> omega

theorem adjoint_word {d : Nat} (hd : 2 ≤ d) (w : Word) (t : Nat) (i : Int) :
    forward d w i ≤ -↑t ↔ i ≤ -(boundary d w t : Int) := by
  induction w generalizing i with
  | nil => rfl
  | cons c w ih => rw [forward, ih, adjoint_letter hd, boundary]

theorem boundary_period (d : Nat) (w : Word) (t : Nat) :
    boundary d w (t + (d+1)) = boundary d w t + (d+1) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [boundary, ih, boundary]
    cases c with
    | a => simp only [back]; omega
    | b => simp only [back, Nat.add_mod_right]; split <;> omega

theorem reset_iff_boundary {d : Nat} (hd : 2 ≤ d) (w : Word) :
    Reset d w ↔ boundary d w 0 + (d+1) ≤ boundary d w 1 := by
  constructor
  · intro h
    let i := -(boundary d w 1 : Int)
    have hmod := h (i % (↑d + 1)) (Int.emod_nonneg _ (by omega))
      (by have := Int.emod_lt_of_pos i (b := ↑d + 1) (by omega); omega)
    rw [run_mod] at hmod
    have h1 := (adjoint_word hd w 1 i).mpr (by unfold i; omega)
    have hn : forward d w i ≤ -↑(0+(d+1) : Nat) := by
      apply Classical.byContradiction
      intro hab
      have h0 : forward d w i + (↑d + 1) = 0 := by
        rw [← Int.emod_eq_of_lt (a := forward d w i + (↑d + 1)) (b := ↑d+1) (by omega)
          (by omega), Int.add_emod_right, hmod]
      omega
    rw [adjoint_word hd, boundary_period] at hn
    unfold i at hn
    omega
  · intro h i hi hit
    let x := (-(boundary d w 0 : Int) - i) % (↑d + 1)
    let y := -(boundary d w 0 : Int) - x
    have hx : 0 ≤ x := Int.emod_nonneg _ (by omega)
    have ht : x < ↑d + 1 := Int.emod_lt_of_pos _ (by omega)
    have h0 := (adjoint_word hd w 0 y).mpr (by unfold y; omega)
    have h1 : ¬ forward d w y ≤ -↑(1 : Nat) :=
      by rw [adjoint_word hd]; unfold y; omega
    have he : forward d w y = 0 := by omega
    have hr : y % (↑d + 1) = i := by
      unfold y x
      rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      have hsub : -(boundary d w 0 : Int) - (-(boundary d w 0 : Int) - i) = i := by omega
      rw [hsub, Int.emod_eq_of_lt hi (by omega)]
    simpa only [hr, he, Int.zero_emod] using run_mod d w y

/-!
  Record each b by the number of a commands strictly to its right.
  The resulting list is weakly decreasing in the original order.
-/

def turns : Word → Nat
  | [] => 0
  | a :: w => turns w + 1
  | b :: w => turns w

def slots : Word → List Nat
  | [] => []
  | a :: w => slots w
  | b :: w => turns w :: slots w

def Ordered (s : List Nat) := s.Pairwise (· ≥ ·)

def Bounded (s : List Nat) (A : Nat) := ∀ t, t ∈ s → t ≤ A

theorem ordered_cons {s : List Nat} {t : Nat} :
    Ordered (t :: s) ↔ Bounded s t ∧ Ordered s := List.pairwise_cons

theorem slots_bounded (w : Word) : Bounded (slots w) (turns w) := by
  induction w with
  | nil => intro t h; cases h
  | cons c w ih =>
    cases c with
    | a => intro t h; exact Nat.le_succ_of_le (ih t h)
    | b =>
      intro t h
      rcases List.mem_cons.mp h with h | h
      · rw [h, turns]; omega
      · exact ih t h

theorem slots_ordered (w : Word) : Ordered (slots w) := by
  induction w with
  | nil => exact List.Pairwise.nil
  | cons c w ih =>
    cases c with
    | a => exact ih
    | b => exact ordered_cons.mpr ⟨slots_bounded w, ih⟩

theorem length_eq (w : Word) : w.length = turns w + (slots w).length := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp only [List.length_cons, turns, slots] <;> omega

theorem word_ext {v w : Word} (ha : turns v = turns w) (hb : slots v = slots w) : v = w := by
  induction v generalizing w with
  | nil =>
    have := length_eq w
    simp only [turns, slots] at ha hb
    rw [← hb, List.length_nil] at this
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | cons c v ih =>
    cases w with
    | nil =>
      have := length_eq (c :: v)
      rw [ha, hb, turns, slots, List.length_nil, List.length_cons] at this
      omega
    | cons e w =>
      cases c <;> cases e <;> simp only [turns, slots, List.cons.injEq] at ha hb
      · exact congrArg (a :: ·) (ih (by omega) hb)
      · have := slots_bounded v (turns w) (by rw [hb]; exact List.mem_cons_self)
        omega
      · have := slots_bounded w (turns v) (by rw [← hb]; exact List.mem_cons_self)
        omega
      · exact congrArg (b :: ·) (ih ha hb.2)

/-- Deleting the kth a from the right moves precisely the slots t ≥ k. -/
def cut (k t : Nat) := if t < k then t else t-1

theorem turns_append (v w : Word) : turns (v ++ w) = turns v + turns w := by
  induction v with
  | nil => exact (Nat.zero_add _).symm
  | cons c v ih => cases c <;> simp only [List.cons_append, turns, ih] <;> omega

theorem cut_slots (p q : Word) :
    slots (p ++ q) = (slots (p ++ a :: q)).map (cut (turns q + 1)) := by
  induction p with
  | nil =>
    symm
    apply List.map_congr_left (g := id) (l := slots q) _ |>.trans (List.map_id _)
    intro t ht
    exact ite_eq_left (Nat.lt_succ_of_le (slots_bounded q t ht))
  | cons c p ih =>
    cases c with
    | a => exact ih
    | b =>
      simp only [List.cons_append, slots, List.map_cons, turns_append, turns, ih]
      rw [cut, ite_eq_right (by omega)]
      congr 1

theorem expose_turn {k : Nat} {w : Word} (hk : 1 ≤ k) (hw : k ≤ turns w) :
    ∃ p q : Word, w = p ++ a :: q ∧ turns q + 1 = k := by
  induction w with
  | nil => simp only [turns] at hw; omega
  | cons c w ih =>
    by_cases h : k ≤ turns w
    · obtain ⟨p, q, hp, hq⟩ := ih h
      exact ⟨c :: p, q, congrArg (c :: ·) hp, hq⟩
    · cases c with
      | a => exact ⟨[], w, rfl, by rw [turns] at hw; omega⟩
      | b => exact False.elim (h hw)

theorem drop_slot (p q : Word) :
    ∃ l r : List Nat, slots (p ++ b :: q) = l ++ turns q :: r ∧ slots (p ++ q) = l ++ r := by
  induction p with
  | nil => exact ⟨[], slots q, rfl, rfl⟩
  | cons c p ih =>
    obtain ⟨l, r, h1, h2⟩ := ih
    cases c with
    | a => exact ⟨l, r, h1, h2⟩
    | b =>
      refine ⟨turns (p ++ q) :: l, r, ?_, ?_⟩
      · simp only [List.cons_append, slots, h1, turns_append, turns]
      · simp only [List.cons_append, slots, h2]

theorem expose_slot {w : Word} {l r : List Nat} {t : Nat}
    (h : slots w = l ++ t :: r) :
    ∃ p q : Word, w = p ++ b :: q ∧ slots (p ++ q) = l ++ r := by
  induction w generalizing l with
  | nil => have hl := congrArg List.length h; simp [slots] at hl
  | cons c w ih =>
    cases c with
    | a =>
      obtain ⟨p, q, hp, hq⟩ := ih h
      exact ⟨a :: p, q, congrArg (a :: ·) hp, hq⟩
    | b =>
      cases l with
      | nil =>
        have ht := (List.cons.inj h).2
        exact ⟨[], w, rfl, ht⟩
      | cons v l =>
        simp only [slots, List.cons_append, List.cons.injEq] at h
        obtain ⟨p, q, hp, hq⟩ := ih h.2
        refine ⟨b :: p, q, congrArg (b :: ·) hp, ?_⟩
        simp only [List.cons_append, slots, hq]
        rw [← h.1, hp, turns_append, turns_append, turns]

/-- Phase 0 counts upper jumps. Phase 1 counts lower jumps. -/
def tick (d phase t j : Nat) := if (t+j) % (d+1) = phase then j+1 else j

def hits (d phase : Nat) : List Nat → Nat
  | [] => 0
  | t :: s => tick d phase t (hits d phase s)

theorem back_zero (d : Nat) (w : Word) :
    boundary d w 0 = turns w + hits d 1 (slots w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c with
    | a => simp only [boundary, turns, slots, back, ih]; omega
    | b => simp only [boundary, turns, slots, back, ih, hits, tick]; split <;> omega

theorem mod_succ {d : Nat} (hd : 2 ≤ d) (t : Nat) :
    (t+1) % (d+1) = 1 ↔ t % (d+1) = 0 := by
  rw [← Nat.mod_add_mod]
  have : t % (d+1) < d+1 := Nat.mod_lt t (by omega)
  by_cases h : t % (d+1) + 1 < d + 1
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show t % (d+1) + 1 = d+1 by omega, Nat.mod_self]; omega

theorem back_one {d : Nat} (hd : 2 ≤ d) (w : Word) :
    boundary d w 1 = turns w + hits d 0 (slots w) + 1 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c with
    | a => simp only [boundary, turns, slots, back, ih]; omega
    | b =>
      simp only [boundary, turns, slots, back, ih, hits, tick, mod_succ hd]
      split <;> omega

def Good (d : Nat) (s : List Nat) : Prop := d + hits d 1 s ≤ hits d 0 s

theorem reset_iff {d : Nat} (hd : 2 ≤ d) (w : Word) : Reset d w ↔ Good d (slots w) := by
  rw [reset_iff_boundary hd, back_zero, back_one hd, Good]; omega

theorem Robust.cut_good {d : Nat} {w : Word} (h : Robust d w) (hd : 2 ≤ d) (k : Nat)
    (hk : 1 ≤ k) (hw : k ≤ turns w) : Good d ((slots w).map (cut k)) := by
  obtain ⟨p, q, rfl, rfl⟩ := expose_turn hk hw
  rw [← cut_slots, ← reset_iff hd]
  exact h.2 p a q rfl

theorem Robust.drop_good {d : Nat} {w : Word} (h : Robust d w) (hd : 2 ≤ d)
    (l r : List Nat) (t : Nat) (hs : slots w = l ++ t :: r) : Good d (l ++ r) := by
  obtain ⟨p, q, hp, hq⟩ := expose_slot hs
  rw [← hq, ← reset_iff hd]
  exact h.2 p b q hp

end Circular
