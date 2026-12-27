import Decompose

/-! Convexity and two-point mixtures. -/
namespace Marriage

open Finset

variable {V K : Type} [Fintype V] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

open scoped Classical

noncomputable def atom (p : Equiv.Perm V) (w : K) (i j : V) : K := if p i = j then w else 0

noncomputable def pair (p q : Equiv.Perm V) (w : K) (i j : V) :=
  atom p w i j + atom q w i j

variable {A B : V → V → ℕ} {p q : Equiv.Perm V} {u v : K} {X Y : V → V → K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem atom_pre (p : Equiv.Perm V) (w : K) (a : V → ℕ) (i j : V) :
    pre a (atom p w i) j = if a (p i) < a j then w else 0 := by
  unfold pre atom
  rw [sum_eq_single (p i)]
  · simp
  · intro k _ ne
    simp [Ne.symm ne]
  simp

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem atom_flip (p : Equiv.Perm V) (w : K) : col (atom p w) = atom p.symm w := by
  funext j i
  unfold col atom
  rw [Equiv.symm_apply_eq, eq_comm (a := j)]

theorem atom_fair (ha : Strict A) (hb : Strict B) (hs : Stable A B p) (hu : 0 ≤ u) :
    Fair A B (atom p u) u := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · unfold atom
    split <;> first | assumption | exact le_rfl
  · simp [atom]
  · change ∑ i, col (atom p u) j i = u
    rw [atom_flip]
    simp [atom]
  rw [slack, atom_flip, atom_pre, atom_pre, atom]
  by_cases eq : p i = j
  · simp only [eq, ↓reduceIte, lt_self_iff_false, zero_add]
    split <;> linarith
  have ne := mt (Equiv.symm_apply_eq p).mp (Ne.symm eq)
  rcases hs i j with e|e
  · rw [ite_eq_left (lt_of_le_of_ne e (fun he => eq (ha _ he)))]
    split_ifs <;> linarith
  rw [ite_eq_left (lt_of_le_of_ne e (fun he => ne (hb _ he)))]
  split_ifs <;> linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem pre_add (a : V → ℕ) (x y : V → K) (j : V) :
    pre a (fun i => x i + y i) j = pre a x j + pre a y j := by
  rw [pre, pre, pre, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by split <;> simp

theorem combine (h : Fair A B X u) (k : Fair A B Y v) :
    Fair A B (fun i j => X i j + Y i j) (u+v) := by
  refine ⟨fun i j => add_nonneg (h.1 i j) (k.1 i j), fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · rw [sum_add_distrib, h.2.1, k.2.1]
  · rw [sum_add_distrib, h.2.2.1, k.2.2.1]
  have e := add_nonneg (h.2.2.2 i j) (k.2.2.2 i j)
  unfold slack col at e ⊢
  rw [pre_add, pre_add]
  linarith

theorem mixture (ha : Strict A) (hb : Strict B) (s : Stable A B p) (z : Stable A B q)
    (hu : 0 ≤ u) : Fair A B (pair p q u) (u + u) :=
  combine (atom_fair ha hb s hu) (atom_fair ha hb z hu)

end Marriage
