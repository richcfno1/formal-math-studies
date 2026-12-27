import Intervals
import Mathlib.Data.Finset.Max

/-!
The transition at i sends a suffix rank from i+1 to a longer rank at i.
This gives an exact parametrization by independent integer contractions.
-/

namespace BarWindow
open Finset
abbrev Line := ℕ → ℤ
abbrev Rules := ℕ → ℤ → ℤ

def Boundary (H E : Line) : Prop :=
  ∀ i, 0 ≤ E i ∧ E i ≤ H i ∧ E i ≤ H (i+1)

def Contractions (H E : Line) (F : Rules) : Prop :=
  ∀ i, F i 0 = 0 ∧ F i (H (i+1)) = E i ∧
    ∀ x y : ℤ, x ≤ y → F i x ≤ F i y ∧ F i y ≤ F i x + (y-x)

def propagate (H : Line) (F : Rules) : Table
  | i,0 => H i
  | i,d+1 => F i (propagate H F (i+1) d)

def spine (R : Table) (i : ℕ) := R i 0
def joint (R : Table) (i : ℕ) := R i 1

variable {H E : Line} {F : Rules} {n : ℕ} {R : Table}

theorem boundary_shape (h : Shape R) : Boundary (spine R) (joint R) :=
  fun i => ⟨h.1 i 1, h.2.1 i 0,h.2.2.1 i 0⟩

theorem propagated_joint (h : Contractions H E F) (i : ℕ) :
    propagate H F i 1 = E i := (h i).2.1

theorem propagated_shape (hb : Boundary H E) (hf : Contractions H E F) :
    Shape (propagate H F) := by
  have hp (i d : ℕ) : 0 ≤ propagate H F i d := by
    induction d generalizing i with
    | zero => exact (hb i).1.trans (hb i).2.1
    | succ d ih =>
      rw [propagate, ← (hf i).1]
      exact ((hf i).2.2 _ _ (ih (i+1))).1
  have hdec (i d : ℕ) : propagate H F i (d+1) ≤ propagate H F i d := by
    induction d generalizing i with
    | zero =>
      rw [propagated_joint hf]
      exact (hb i).2.1
    | succ d ih =>
      change F i (propagate H F (i+1) (d+1)) ≤ F i (propagate H F (i+1) d)
      exact ((hf i).2.2 _ _ (ih (i+1))).1
  refine ⟨hp,hdec,?_,?_⟩
  · intro i d
    rw [propagate]
    have ha := ((hf i).2.2 _ _ (hp (i+1) d)).2
    rw [(hf i).1] at ha
    omega
  · intro i d
    have ha := ((hf i).2.2 _ _ (hdec (i+1) d)).2
    change F i (propagate H F (i+1) d) + _ ≤
      _ + F i (propagate H F (i+1) (d+1))
    omega

theorem propagated_cut (hc : ∀ i, n ≤ i → H i = 0) (hf : Contractions H E F) :
    Cut n (propagate H F) := by
  intro i d h
  induction d generalizing i with
  | zero => exact hc _ h
  | succ d ih => rw [propagate, ih _ (by omega), (hf i).1]

theorem row_drop (hs : Shape R) (i : ℕ) {d e : ℕ} (h : d ≤ e) :
    R i e ≤ R i d ∧
    R i (d+1) - R i (e+1) ≤ R (i+1) d - R (i+1) e := by
  induction h with
  | refl => simp
  | @step e _ ih =>
    have hd := hs.2.1 i e
    have ha := hs.2.2.2 i e
    change R i (e+1) ≤ _ ∧ R i (d+1) - R i (e+2) ≤ R (i+1) d - R (i+1) (e+1)
    omega

def cone (R : Table) (i : ℕ) (x : ℤ) (d : ℕ) : ℤ :=
  R i (d+1) + max 0 (x - R (i+1) d)

def extend (n : ℕ) (R : Table) (i : ℕ) (x : ℤ) : ℤ :=
  ((range (n+1)).image (cone R i x)).min'
    ((nonempty_range_iff.mpr (Nat.succ_ne_zero n)).image _)

theorem extend_le (n : ℕ) (R : Table) (i : ℕ) (x : ℤ) {d : ℕ} (hd : d ≤ n) :
    extend n R i x ≤ cone R i x d :=
  min'_le _ _ (mem_image.mpr ⟨d,mem_range.mpr (by omega),rfl⟩)

theorem extend_witness (n : ℕ) (R : Table) (i : ℕ) (x : ℤ) :
    ∃ d, d ≤ n ∧ cone R i x d = extend n R i x := by
  obtain ⟨d,hd,he⟩ := mem_image.mp
    (show extend n R i x ∈ (range (n+1)).image (cone R i x) from min'_mem ..)
  exact ⟨d,Nat.le_of_lt_succ (mem_range.mp hd),he⟩

theorem extend_exact (hc : Cut n R) (hs : Shape R) (i d : ℕ) :
    extend n R i (R (i+1) d) = R i (d+1) := by
  apply le_antisymm
  · by_cases hd : d ≤ n
    · exact (extend_le n R i _ hd).trans (by simp [cone])
    · refine (extend_le n R i _ le_rfl).trans ?_
      rw [cone,hc i _ (by omega), hc (i+1) d (by omega),hc (i+1) n (by omega),
        hc i _ (by omega)]
      decide
  · obtain ⟨e,_,he⟩ := extend_witness n R i (R (i+1) d)
    rw [← he, cone]
    rcases le_total d e with h | h
    · have := row_drop hs i h
      omega
    · have := (row_drop hs i (show e+1 ≤ d+1 by omega)).1
      omega

theorem extend_rules (hc : Cut n R) (hs : Shape R) :
    Contractions (spine R) (joint R) (extend n R) := by
  intro i
  refine ⟨?_,extend_exact hc hs i 0,?_⟩
  · have h := extend_exact hc hs i n
    rw [hc (i+1) n (by omega),hc i (n+1) (by omega)] at h
    exact h
  · intro x y hxy
    obtain ⟨d,hd,he⟩ := extend_witness n R i x
    obtain ⟨e,he',hh⟩ := extend_witness n R i y
    have h₁ := extend_le n R i y hd
    have h₂ := extend_le n R i x he'
    unfold cone at *
    omega

theorem extend_reconstruct (hc : Cut n R) (hs : Shape R) :
    propagate (spine R) (extend n R) = R := by
  funext i d
  induction d generalizing i with
  | zero => rfl
  | succ d ih => rw [propagate, ih, extend_exact hc hs]

end BarWindow
