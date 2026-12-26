import Menus

/-! Dynamic comparison. A strict transfer survives a common draw up to a tie.
A tie is handled by the layer-cake estimate for the corresponding relabelling. -/

namespace Coupons
open Finset
noncomputable section

abbrev Stock (α : Type) := α → ℕ
abbrev Record := List (ℕ → ℕ)

variable {α Ω : Type} [Fintype Ω]

def cap [Fintype α] (x : Stock α) (k : ℕ) := ∑ i, min (x i) k

def takeOne [DecidableEq α] (x : Stock α) (i : α) : Stock α :=
  fun a => x a + if a = i then 1 else 0

/-- The history of offers is newest first. Policies see it, the entire
current inventory, and the offer that must be acted on. -/
structure Plan (L : Law α Ω) where
  pick : List Ω → Stock α → Ω → α
  legal : ∀ w x a, pick w x a ∈ L.menu a

def Greedy {L : Law α Ω} (P : Plan L) :=
  ∀ (w : List Ω) (x : Stock α) (a : Ω) (i : α), i ∈ L.menu a → x (P.pick w x a) ≤ x i

def Least (L : Law α Ω) (x : Stock α) (a : Ω) (i : α) :=
  i ∈ L.menu a ∧ ∀ j ∈ L.menu a, x i ≤ x j

def firstMin (L : Law α Ω) (x : Stock α) (a : Ω) : α :=
  Classical.choose (exists_min_image (L.menu a) x (L.available a))

theorem firstMin_spec (L : Law α Ω) (x : Stock α) (a : Ω) :
    Least L x a (firstMin L x a) :=
  Classical.choose_spec (exists_min_image (L.menu a) x (L.available a))

def defaultPlan (L : Law α Ω) : Plan L where
  pick _ x a := firstMin L x a
  legal _ x a := (firstMin_spec L x a).1

theorem default_greedy (L : Law α Ω) : Greedy (defaultPlan L) :=
  fun _ x a => (firstMin_spec L x a).2

theorem record_refl (h : Record) : List.Forall₂ (· ≤ ·) h h := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => exact .cons le_rfl ih

variable [Fintype α]

/-- The terminal state and the complete earlier capped profiles are observable
in the payoff. Higher profiles, coordinate by coordinate, can only help. -/
structure Prize (α : Type) [Fintype α] where
  reward : Stock α → Record → ℝ
  bounds : ∀ x h, 0 ≤ reward x h ∧ reward x h ≤ 1
  mono : ∀ x y h k, cap x ≤ cap y → List.Forall₂ (· ≤ ·) h k → reward x h ≤ reward y k

variable [DecidableEq α]

theorem cap_take (x : Stock α) (i : α) (k : ℕ) :
    cap (takeOne x i) k = cap x k + if x i < k then 1 else 0 := by
  have h (j : α) : min (takeOne x i j) k =
      min (x j) k + if j = i then (if x i < k then 1 else 0) else 0 := by
    by_cases h : j = i
    · subst j
      simp only [takeOne, ite_true]
      split <;> omega
    · simp [takeOne, h]
  simp only [cap, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

omit [Fintype α] in
theorem take_comm (x : Stock α) (i j : α) :
    takeOne (takeOne x i) j = takeOne (takeOne x j) i := by
  funext k
  simp only [takeOne, add_right_comm]

omit [Fintype α] in
theorem take_tie (x : Stock α) (i j : α) (hx : x i = x j) :
    (fun k => takeOne x i (Equiv.swap i j k)) = takeOne x j := by
  funext k
  by_cases h : k = i
  · subst k
    by_cases hij : i = j
    · subst j; simp
    · simp [takeOne, hij, Ne.symm hij, hx]
  by_cases h' : k = j
  · subst k; simp [takeOne, hx]
  · simp [takeOne, Equiv.swap_apply_of_ne_of_ne h h', h, h']

/-- A one-unit move toward balance, or a relabelling of co-offered types. -/
inductive Move (L : Law α Ω) : Stock α → Stock α → Prop
  | rename (x : Stock α) (i j : α) (hl : Linked L i j) :
      Move L x (fun k => x (Equiv.swap i j k))
  | shift (x : Stock α) (i j : α) (hl : Linked L i j) (hx : x j < x i) :
      Move L (takeOne x i) (takeOne x j)

variable (L : Law α Ω) (U : Prize α)

omit [Fintype α] in
theorem move_le (x : Stock α) (i j : α) (hl : Linked L i j) (hx : x j ≤ x i) :
    Move L (takeOne x i) (takeOne x j) := by
  rcases hx.eq_or_lt with h | h
  · rw [← take_tie x i j h.symm]
    exact .rename _ _ _ hl
  · exact .shift _ _ _ hl h

theorem move_cap {x y : Stock α} (h : Move L x y) : cap x ≤ cap y := by
  intro k
  cases h with
  | rename z i j hl =>
    exact (Equiv.sum_comp (Equiv.swap i j) (fun a => min (x a) k)).symm.le
  | shift z i j hl hx =>
    rw [cap_take, cap_take]
    simp only [add_le_add_iff_left]
    split <;> split <;> omega

theorem move_step {x y : Stock α} (h : Move L x y) (ε : ℝ) (he : 0 ≤ ε)
    (ht : Tolerance L ε) :
    ∃ σ : α → α, (∀ i, Move L (takeOne x (σ i)) (takeOne y i)) ∧
      ∀ f : α → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) → eval L f ≤ eval L (fun i => f (σ i)) + ε := by
  cases h with
  | rename z i j hl =>
    refine ⟨Equiv.swap i j, ?_, eval_flip L i j ε he ht hl⟩
    intro a
    have e : (fun k => takeOne x (Equiv.swap i j a) (Equiv.swap i j k)) =
        takeOne (fun k => x (Equiv.swap i j k)) a := by
      funext k
      simp [takeOne]
    rw [← e]
    exact .rename _ _ _ hl
  | shift z i j hl hx =>
    refine ⟨id, ?_, fun _ _ => le_add_of_nonneg_right he⟩
    intro a
    rw [id_eq, take_comm z i a, take_comm z j a]
    apply move_le _ _ _ _ hl
    simp only [takeOne]
    split <;> split <;> omega

def play (P : Plan L) : ℕ → Stock α → Record → List Ω → ℝ
  | 0, x, h, _ => U.reward x h
  | n + 1, x, h, w => mean L fun a =>
      play P n (takeOne x (P.pick w x a)) (cap x :: h) (a :: w)

def opt : ℕ → Stock α → Record → ℝ
  | 0, x, h => U.reward x h
  | n + 1, x, h => eval L fun i => opt n (takeOne x i) (cap x :: h)

theorem opt_bounds (n : ℕ) (x : Stock α) (h : Record) :
    0 ≤ opt L U n x h ∧ opt L U n x h ≤ 1 := by
  induction n generalizing x h with
  | zero => exact U.bounds _ _
  | succ n ih =>
    rw [opt, eval]
    constructor
    · exact (mean_const L 0).symm.le.trans (mean_mono L fun _ _ => (ih _ _).1)
    · exact (mean_mono L (g := fun _ => 1) fun _ _ => (ih _ _).2).trans_eq (mean_const L 1)

theorem play_le_opt (P : Plan L) (n : ℕ) (x : Stock α) (h : Record) (w : List Ω) :
    play L U P n x h w ≤ opt L U n x h := by
  induction n generalizing x h w with
  | zero => exact le_rfl
  | succ n ih =>
    rw [play, opt, eval]
    apply mean_mono
    intro a _
    exact (ih _ _ _).trans (le_peak L (fun i => opt L U n (takeOne x i) (cap x :: h)) a _ (P.legal w x a))

theorem opt_move (ε : ℝ) (he : 0 ≤ ε) (ht : Tolerance L ε)
    (n : ℕ) (x y : Stock α) (h k : Record) (hm : Move L x y)
    (hk : List.Forall₂ (· ≤ ·) h k) :
    opt L U n x h ≤ opt L U n y k + n * ε := by
  induction n generalizing x y h k with
  | zero =>
    simpa only [opt, Nat.cast_zero, zero_mul, add_zero] using
      U.mono x y h k (move_cap L hm) hk
  | succ n ih =>
    obtain ⟨σ, hs, hb⟩ := move_step L hm ε he ht
    rw [opt, opt]
    let f := fun i => opt L U n (takeOne x i) (cap x :: h)
    let g := fun i => opt L U n (takeOne y i) (cap y :: k)
    have h₁ := hb f (fun _ => opt_bounds L U _ _ _)
    have h₂ := eval_shift L (fun i => f (σ i)) g (n * ε)
      (fun _ _ i _ => ih _ _ _ _ (hs i) (.cons (move_cap L hm) hk))
    change eval L f ≤ eval L g + _ * ε
    rw [Nat.cast_succ]
    linarith only [h₁, h₂]

theorem greedy_gap (ε : ℝ) (he : 0 ≤ ε) (ht : Tolerance L ε)
    (G : Plan L) (hg : Greedy G) (n : ℕ) (x : Stock α) (h : Record) (w : List Ω) :
    opt L U n x h ≤ play L U G n x h w + (n.choose 2 : ℝ) * ε := by
  induction n generalizing x h w with
  | zero => simp [opt, play]
  | succ n ih =>
    rw [opt, eval, play, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
    apply mean_shift
    intro a ha
    apply peak_le
    intro i hi
    have hm := move_le L x i (G.pick w x a) ⟨a, ha, hi, G.legal w x a⟩ (hg w x a i hi)
    have ho := opt_move L U ε he ht n _ _ _ _ hm (record_refl (cap x :: h))
    linarith only [ho, ih (takeOne x (G.pick w x a)) (cap x :: h) (a :: w)]

/-- Uniform over all initial stocks, all monotone path prizes, every tie rule
and every adapted competing policy. -/
theorem regret (ε : ℝ) (he : 0 ≤ ε) (ht : Tolerance L ε)
    (P G : Plan L) (hg : Greedy G) (n : ℕ) (x : Stock α) :
    play L U P n x [] [] ≤ play L U G n x [] [] + (n.choose 2 : ℝ) * ε :=
  (play_le_opt L U P n x [] []).trans (greedy_gap L U ε he ht G hg n x [] [])

end
end Coupons
