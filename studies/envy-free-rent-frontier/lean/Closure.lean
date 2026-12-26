import Margins

/-! Finite elimination of price differences. No assumption on the order of the pivots. -/
namespace Rent
open Finset
variable {V : Type} {W : V → V → ℤ}

def via (W : V → V → ℤ) (k i j : V) := min (W i j) (W i k + W k j)

def sweep (W : V → V → ℤ) : List V → V → V → ℤ
  | [] => W
  | k :: ks => via (sweep W ks) k

def Closed (C : V → V → ℤ) : Prop :=
  (∀ i, C i i = 0) ∧ ∀ i k j, C i j ≤ C i k + C k j

theorem sweep_le (L : List V) : sweep W L ≤ W := by
  induction L with
  | nil => exact le_rfl
  | cons k ks ih =>
    exact fun i j => (min_le_left _ _).trans (ih i j)

theorem sweep_iff (L : List V) (x : V → ℤ) :
    Supports (sweep W L) x ↔ Supports W x := by
  constructor
  · exact fun h i j => (h i j).trans (sweep_le L i j)
  · intro h
    induction L with
    | nil => exact h
    | cons k ks ih =>
      intro i j
      have a := ih i k
      have b := ih k j
      exact le_min (ih i j) (by omega)

theorem sweep_triangle (L : List V) (hn : ∀ k, 0 ≤ sweep W L k k) (i k j : V)
    (hk : k ∈ L) : sweep W L i j ≤ sweep W L i k + sweep W L k j := by
  induction L generalizing i j with
  | nil => simp at hk
  | cons b bs ih =>
    let A := sweep W bs
    have hA (u : V) : 0 ≤ A u u := (hn u).trans (min_le_left _ _)
    change via A b i j ≤ via A b i k + via A b k j
    have hbo : 0 ≤ A b b := hA b
    rcases List.mem_cons.mp hk with he | hk
    · subst k
      unfold via
      omega
    · have f : A i j ≤ A i k + A k j := ih hA i j hk
      have g : A i b ≤ A i k + A k b := ih hA i b hk
      have a : A b j ≤ A b k + A k j := ih hA b j hk
      have d : A b b ≤ A b k + A k b := ih hA b b hk
      unfold via
      omega

variable [Fintype V]

noncomputable def close (W : V → V → ℤ) := sweep W univ.toList

theorem close_iff (x : V → ℤ) : Supports (close W) x ↔ Supports W x :=
  sweep_iff _ x

theorem close_le (W : V → V → ℤ) : close W ≤ W := sweep_le _

theorem close_valid (hz : ∀ i, W i i = 0) (hn : ∀ i, 0 ≤ close W i i) :
    Closed (close W) := by
  refine ⟨fun i => le_antisymm ((close_le W i i).trans (hz i).le) (hn i), ?_⟩
  exact fun i k j => sweep_triangle _ hn i k j (by simp)

theorem close_nonneg {x : V → ℤ} (h : Supports W x) (i : V) : 0 ≤ close W i i := by
  simpa using (close_iff x).mpr h i i

omit [Fintype V] in
theorem column (h : Closed W) (j : V) : Supports W (fun i => W i j) :=
  fun i k => sub_le_iff_le_add.mpr (h.2 i k j)

omit [Fintype V] in
theorem roundtrip (h : Closed W) (i j : V) : 0 ≤ W i j + W j i :=
  (h.1 i).ge.trans (h.2 i j i)

omit [Fintype V] in
theorem intrinsic (h : Closed W) (i j : V) (b : ℤ) :
    (∀ x, Supports W x → x i - x j ≤ b) ↔ W i j ≤ b := by
  constructor
  · intro f
    simpa [h.1] using f _ (column h j)
  · exact fun f x hx => (hx i j).trans f

theorem feasible_iff [Nonempty V] (hz : ∀ i, W i i = 0) :
    (∃ x, Supports W x) ↔ ∀ i, 0 ≤ close W i i := by
  refine ⟨fun ⟨_,h⟩ => close_nonneg h, fun hn => ?_⟩
  exact ⟨_, (close_iff _).mp (column (close_valid hz hn) (Classical.arbitrary V))⟩

end Rent
