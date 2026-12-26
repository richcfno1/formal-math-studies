import Box

/-! A local tight comparison may propagate a price increase. The smallest
possible nonempty propagation is a block of globally fixed differences. -/
namespace Rent
open Finset

variable {V : Type} {C : V → V → ℤ} {x y : V → ℤ} {i j k : V}

def Tied (C : V → V → ℤ) (i j : V) := C i j + C j i = 0

theorem tied_fixed (hx : Supports C x) (h : Tied C i j) :
    x i - x j = C i j := by
  have := hx i j
  have := hx j i
  unfold Tied at h
  omega

theorem tied_iff (hc : Closed C) (i j : V) :
    Tied C i j ↔ ∀ x y, Supports C x → Supports C y → x i - x j = y i - y j := by
  refine ⟨fun h _ _ hx hy => (tied_fixed hx h).trans (tied_fixed hy h).symm, fun h => ?_⟩
  have he := h _ _ (column hc j) (column hc i)
  rw [hc.1, hc.1] at he
  unfold Tied
  omega

variable [Fintype V]

def block (C : V → V → ℤ) (i : V) : Finset V :=
  univ.filter (fun j => C i j + C j i = 0)

def follows (C : V → V → ℤ) (x : V → ℤ) (i : V) : Finset V :=
  univ.filter (fun j => x i - x j = C i j)

theorem mem_block : j ∈ block C i ↔ Tied C i j := by simp [block, Tied]

theorem mem_follows : j ∈ follows C x i ↔ x i - x j = C i j := by simp [follows]

theorem mem_self (hc : Closed C) (i : V) : i ∈ block C i := by simp [block, hc.1]

theorem follows_self (hc : Closed C) (x : V → ℤ) (i : V) : i ∈ follows C x i := by
  simp [follows, hc.1]

theorem follows_sub (hc : Closed C) (hx : Supports C x) (h : j ∈ follows C x i) :
    follows C x j ⊆ follows C x i := by
  intro k hk
  have := mem_follows.mp h
  have := mem_follows.mp hk
  have := hc.2 i j k
  have := hx i k
  apply mem_follows.mpr
  omega

theorem forced_move (hy : Supports C y) (hi : x i < y i) (h : j ∈ follows C x i) :
    x j < y j := by
  have := mem_follows.mp h
  have := hy i j
  omega

theorem minimal_move (hc : Closed C) (hx : Supports C x) (hy : Supports C y)
    (hle : x ≤ y) (hne : x ≠ y) :
    ∃ i, x i < y i ∧ follows C x i = block C i := by
  let S := univ.filter fun i => x i < y i
  have hs : S.Nonempty := by
    by_contra h
    apply hne
    exact le_antisymm hle fun i => le_of_not_gt fun hlt =>
      h ⟨i, mem_filter.mpr ⟨mem_univ _,hlt⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun i => (follows C x i).card) hs
  have hii := (mem_filter.mp hi).2
  refine ⟨i,hii,?_⟩
  ext j
  rw [mem_block]
  refine ⟨fun hj => ?_, fun h => mem_follows.mpr (tied_fixed hx h)⟩
  have hj' : j ∈ S := mem_filter.mpr ⟨mem_univ _, forced_move hy hii hj⟩
  have he := eq_of_subset_of_card_le (follows_sub hc hx hj) (hmin j hj')
  have := mem_follows.mp (show i ∈ follows C x j by rw [he]; exact follows_self hc x i)
  have := mem_follows.mp hj
  unfold Tied
  omega

variable [DecidableEq V]

def raiseByOne (x : V → ℤ) (S : Finset V) (i : V) : ℤ :=
  x i + if i ∈ S then 1 else 0

omit [Fintype V] in
theorem raise_ge (x : V → ℤ) (S : Finset V) : x ≤ raiseByOne x S := by
  intro i
  change x i ≤ x i + _
  split <;> omega

theorem raise_total (x : V → ℤ) (S : Finset V) :
    total (raiseByOne x S) = total x + S.card := by
  simp [total, raiseByOne, sum_add_distrib]

theorem raise_support (hc : Closed C) (hx : Supports C x) (k : V) :
    Supports C (raiseByOne x (follows C x k)) := by
  intro i j
  have := hx i j
  unfold raiseByOne
  split_ifs with hi hj hj
  · omega
  · have h : x i - x j ≠ C i j := fun he =>
      hj (follows_sub hc hx hi (mem_follows.mpr he))
    omega
  · omega
  · omega

theorem step (hc : Closed C) (hx : Supports C x) (hy : Supports C y)
    (hle : x ≤ y) (hne : x ≠ y) :
    ∃ i, Supports C (raiseByOne x (block C i)) ∧ raiseByOne x (block C i) ≤ y := by
  obtain ⟨i,hi,hf⟩ := minimal_move hc hx hy hle hne
  refine ⟨i, ?_⟩
  rw [← hf]
  refine ⟨raise_support hc hx i, fun j => ?_⟩
  change x j + _ ≤ y j
  split
  next hj => exact forced_move hy hi hj
  next => simpa using hle j

end Rent
