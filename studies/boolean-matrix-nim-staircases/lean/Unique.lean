import Triangle

namespace MatrixNim
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {s t : Finset V} {E : V → V → Prop} {p : V → V} {x y : V}

variable {n i j r : ℕ} {f : Line → Line} {b : Bool}

def idx (f : Line → Line) (b : Bool) (i : ℕ) := (f (b,i)).2

theorem index_eq (h : Match Prod.fst (rect n n) f) (b : Bool) (a : i < n) :
    f (b,i) = (b,idx f b i) := by
  have eq := h.side_eq (x := (b,i)) (in_square.mpr a)
  exact Prod.ext eq rfl

theorem index_lt (h : Match Prod.fst (rect n n) f) (b : Bool) (a : i < n) :
    idx f b i < n :=
  in_square.mp (h.mem (x := (b,i)) (in_square.mpr a))

theorem index_ne (h : Match Prod.fst (rect n n) f) (b : Bool) (a : i < n) :
    idx f b i ≠ i := by
  intro ne
  exact h.diff (in_square.mpr a) ((index_eq h b a).trans (by rw [ne]))

theorem index_inv (h : Match Prod.fst (rect n n) f) (b : Bool) (a : i < n) :
    idx f b (idx f b i) = i := by
  have eq := h.inv (x := (b,i)) (in_square.mpr a)
  rw [index_eq h b a] at eq
  exact congrArg Prod.snd eq

theorem row_constraint (h : Match Prod.fst (rect n n) f)
    (d : Block (cell upper) (rect n n) f) (a : i < n) (c : j < n) (le : i ≤ j) :
    idx f false i ≤ j ∨ idx f false i ≤ idx f true j := by
  have x := d (false,i) (in_square.mpr a) (true,j) (in_square.mpr c) (.inl ⟨rfl,rfl,le⟩)
  rw [index_eq h false a,index_eq h true c] at x
  simpa [cell,upper] using x

theorem col_constraint (h : Match Prod.fst (rect n n) f)
    (d : Block (cell upper) (rect n n) f) (a : i < n) (c : j < n) (le : i ≤ j) :
    i ≤ idx f true j ∨ idx f false i ≤ idx f true j := by
  have x := d (true,j) (in_square.mpr c) (false,i) (in_square.mpr a) (.inr ⟨rfl,rfl,le⟩)
  rw [index_eq h false a,index_eq h true c] at x
  simpa [cell,upper] using x

def Initial (f : Line → Line) (r : ℕ) :=
  ∀ b i, i < r → idx f b i = partner i

theorem free (h : Match Prod.fst (rect n n) f) (u : Initial f r) (ev : r % 2 = 0)
    (b : Bool) (a : i < n) (l : r ≤ i) : r ≤ idx f b i := by
  by_contra ne
  have x := u b (idx f b i) (by omega)
  rw [index_inv h b a] at x
  unfold partner at x
  split at x <;> omega

theorem next_pair (h : Match Prod.fst (rect n n) f)
    (d : Block (cell upper) (rect n n) f)
    (u : Initial f r) (ev : r % 2 = 0) (a : r < n) :
    r + 1 < n ∧ Initial f (r+2) := by
  let c := idx f true r
  have lo : r < c := by
    have := index_ne h true a
    have := free h u ev true a (Nat.le_refl r)
    unfold c
    omega
  have hi : c < n := index_lt h true a
  have ci : idx f true c = r := index_inv h true a
  have aa : r+1 < n := by omega
  have tight (k : ℕ) (le : r < k) (lt : k ≤ c) : idx f false k = r := by
    have kk : k < n := by omega
    have := col_constraint h d kk hi lt
    have := free h u ev false kk (by omega)
    omega
  have x := tight (r+1) (by omega) (by omega)
  have y := tight c lo (Nat.le_refl _)
  have z := index_inv h false aa
  have z' := index_inv h false hi
  rw [x] at z
  rw [y] at z'
  have ce : c = r+1 := by omega
  rw [ce] at ci
  refine ⟨aa,?_⟩
  intro b i l
  by_cases p : i < r
  · exact u b i p
  have ct : idx f true r = r+1 := ce
  have e : i = r ∨ i = r+1 := by omega
  rcases e with rfl | rfl <;> cases b <;> unfold partner <;> split <;> omega

theorem complete_pairs (h : Match Prod.fst (rect n n) f)
    (d : Block (cell upper) (rect n n) f)
    {r : ℕ} (u : Initial f r) (ev : r % 2 = 0) (a : r ≤ n) :
    n % 2 = 0 ∧ Initial f n := by
  by_cases e : r = n
  · subst r; exact ⟨ev,u⟩
  obtain ⟨lt,v⟩ := next_pair h d u ev (by omega)
  exact complete_pairs h d v (by omega) (by omega)
termination_by n-r
decreasing_by omega

theorem unique_defense (h : Match Prod.fst (rect n n) f) :
    Works (cell upper) (rect n n) f ↔
      n % 2 = 0 ∧ ∀ x ∈ rect n n, f x = adjacent x := by
  rw [local_iff (cell_board upper) h]
  constructor
  · intro d
    obtain ⟨ev,u⟩ := complete_pairs h d (r := 0) (by intro _ _ e; omega) rfl (Nat.zero_le _)
    refine ⟨ev, ?_⟩
    rintro ⟨b,i⟩ a
    have e : i < n := in_square.mp a
    rw [index_eq h b e,u b i e]
    rfl
  · rintro ⟨_,u⟩ x a y b e
    rw [u x a,u y b]
    exact adjacent_block n x a y b e

theorem defended_iff (n : ℕ) :
    Defended (cell upper) Prod.fst (rect n n) ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨f,h,w⟩
    exact ((unique_defense h).mp w).1
  · intro ev
    exact ⟨_,adjacent_match n ev,
      local_sufficient (cell_board upper) (adjacent_match n ev) (adjacent_block n)⟩

end
end MatrixNim
