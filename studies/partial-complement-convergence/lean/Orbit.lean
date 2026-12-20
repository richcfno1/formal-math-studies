import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Dispersion
open Finset


abbrev Seq := ℕ → ℕ

def R (r : Seq) : Prop :=
  r 0 = 1 ∧ StrictMono r ∧ {x : ℕ | 0 < x ∧ x ∉ Set.range r}.Infinite

def miss (r : Seq) (x : ℕ) : Prop := x ∉ Set.range r

/-- Zero is the zeroth missing number. Positive indices agree with the paper. -/
def star (r : Seq) := Nat.nth (miss r)

def T (r : Seq) : Seq
  | 0 => 1
  | j+1 => star r (T r j)

def gap (r : Seq) (i : ℕ) := r (i+1) - r i - 1
def area (d : Seq) (i : ℕ) := ∑ x ∈ range i, d x

open scoped Classical in
def occ (r : Seq) (y : ℕ) := Nat.count (fun x => x ∈ Set.range r) y

variable {r : Seq} {i j x y : ℕ}

theorem R.inf (h : R r) : (Set.ofPred (miss r)).Infinite :=
  h.2.2.mono (by intro x hx; exact hx.2)

theorem R.pos (h : R r) (i : ℕ) : 0 < r i :=
  (show 0 < r 0 by rw [h.1]; decide).trans_le (h.2.1.monotone (Nat.zero_le _))

theorem R.star_zero (h : R r) : star r 0 = 0 :=
  Nat.nth_zero_of_zero (fun ⟨i,e⟩ => (h.pos i).ne' e)

theorem occ_mono (r : Seq) : Monotone (occ r) := by
  classical
  intro x y u
  rw [occ,occ,Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  exact card_le_card (filter_subset_filter _ (range_mono u))

theorem R.occ_val (h : R r) (i : ℕ) : occ r (r i) = i := by
  classical
  have t : (range (r i)).filter (fun x => x ∈ Set.range r) = (range i).image r := by
    ext x
    rw [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨u,j,rfl⟩
      exact ⟨j,mem_range.mpr (h.2.1.lt_iff_lt.mp u),rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨h.2.1 (mem_range.mp hj),j,rfl⟩
  rw [occ,Nat.count_eq_card_filter_range,t,card_image_of_injective _ h.2.1.injective,card_range]

theorem R.occ_lt (h : R r) : i < occ r y ↔ r i < y := by
  classical
  constructor
  · contrapose!
    intro u
    exact (occ_mono _ u).trans (h.occ_val _).le
  intro u
  have a : occ r (r i+1) = i+1 := by
    have w : r i ∈ Set.range r := ⟨i,rfl⟩
    rw [occ,Nat.count_succ,ite_eq_left w,← occ,h.occ_val]
  exact (show i < occ r (r i+1) by omega).trans_le (occ_mono _ u)

theorem R.occ_star (h : R r) (x : ℕ) : occ r (star r x) + x = star r x := by
  classical
  have a := Nat.count_nth_of_infinite h.inf x
  change Nat.count (miss r) (star r x) = x at a
  have w := card_filter_add_card_filter_not (s := range (star r x)) (fun t => t ∈ Set.range r)
  rw [occ,Nat.count_eq_card_filter_range]
  rw [Nat.count_eq_card_filter_range] at a
  rw [card_range] at w
  have g : (range (star r x)).filter (miss r) =
      (range (star r x)).filter (fun t => t ∉ Set.range r) := by ext z; simp [miss]
  rw [g] at a
  omega

theorem R.separate (h : R r) (x i : ℕ) : star r x ≠ r i :=
  fun e => Nat.nth_mem_of_infinite h.inf x ⟨i,e.symm⟩

theorem R.star_gt (h : R r) (u : 0 < x) : x < star r x := by
  have a : 0 < star r x := by rw [← h.star_zero]; exact Nat.nth_strictMono h.inf u
  have b := h.separate x 0
  have c := h.1
  have w := h.occ_lt.mpr (show r 0 < star r x by omega)
  have := h.occ_star x
  omega

theorem R.iter_pos (h : R r) (i : ℕ) : 0 < T r i := by
  induction i with
  | zero => exact Nat.one_pos
  | succ i ih => exact ih.trans (h.star_gt ih)

theorem R.transpose (h : R r) : R (T r) := by
  refine ⟨rfl,strictMono_nat_of_lt_succ (fun i => h.star_gt (h.iter_pos i)),?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro n
  refine ⟨r (n+1),⟨h.pos _,?_⟩,lt_of_lt_of_le (Nat.lt_succ_self n) (h.2.1.id_le _)⟩
  rintro ⟨i,eq⟩
  cases i with
  | zero => exact (h.2.1 (Nat.zero_lt_succ n)).ne (h.1.trans eq)
  | succ i => exact h.separate _ _ eq

theorem R.total (h : R r) (i : ℕ) : r i = i + 1 + area (gap r) i := by
  induction i with
  | zero => simpa [area] using h.1
  | succ i ih =>
    have : r i < r (i+1) := h.2.1 (Nat.lt_succ_self i)
    rw [area,sum_range_succ,← area,gap]
    omega

end Dispersion
