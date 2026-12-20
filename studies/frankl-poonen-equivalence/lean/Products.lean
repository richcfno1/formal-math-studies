import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A power construction for union-closed families

Suppose a rational frequency bound is valid for every finite union-closed family.
Cover the rows of a family by classes so that the unions from
two classes always lie in a single class. The same bound holds for the union
of just the classes of largest cardinality, with multiplicity for overlaps.
These rows need not be closed.

The proof takes k+1 copies of the ground set and synchronizes class labels.
All estimates are finite inequalities on natural numbers.
-/

namespace StrictMajority
open Finset

abbrev Family (I : Type) := Finset (I → Bool)

def join {I : Type} (x y : I → Bool) : I → Bool := fun i => x i || y i

def freq {I : Type} (A : Family I) (i : I) : ℕ :=
  (A.filter fun x => x i = true).card

def Bound (c d : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (F : Family I),
    (∃ x ∈ F, ∃ i, x i = true) →
    (∀ x ∈ F, ∀ y ∈ F, join x y ∈ F) →
    ∃ i, c * F.card ≤ d * freq F i

theorem gap (n M : ℕ) : ∃ k : ℕ, M * n^k < (n+1)^k := by
  have aux (k : ℕ) : k * n^k ≤ (n+1)^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : n^(k+1) ≤ (n+1)^(k+1) := Nat.pow_le_pow_left (by omega) _
      calc
        (k+1) * n^(k+1) = k * n^k * n + n^(k+1) := by ring
        _ ≤ (n+1)^(k+1) * n + (n+1)^(k+1) :=
          Nat.add_le_add (Nat.mul_le_mul_right n ih) h
        _ = (n+1)^(k+1+1) := by ring
  let k := M*n + 1
  by_cases hn : n = 0
  · exact ⟨1, by simp [hn]⟩
  refine ⟨k+1, ?_⟩
  calc
    M * n^(k+1) = (M*n) * n^k := by ring
    _ < k * n^k := Nat.mul_lt_mul_of_pos_right (by unfold k; omega)
      (Nat.pow_pos (by omega))
    _ ≤ (n+1)^(k+1) := aux k

variable {I : Type}

def copies (k : ℕ) (A : Family I) : Finset (Fin (k+1) → I → Bool) :=
  Fintype.piFinset fun _ => A

theorem copies_card (k : ℕ) (A : Family I) :
    (copies k A).card = A.card^(k+1) :=
  Fintype.card_piFinset_const A (k+1)

theorem copies_freq (k : ℕ) (A : Family I) (t : Fin (k+1)) (i : I) :
    ((copies k A).filter fun x => x t i = true).card = freq A i * A.card^k := by
  let f : Fin (k+1) → Family I := fun j => if j = t then A.filter (fun x => x i = true) else A
  have he : ((copies k A).filter fun x => x t i = true) = Fintype.piFinset f := by
    ext x
    rw [mem_filter, copies, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hx, hi⟩ j
      by_cases hj : j = t
      · subst j; simp [f, hx, hi]
      · simp [f, hj, hx]
    · intro h
      have ht := h t
      simp only [f, ite_true, mem_filter] at ht
      refine ⟨fun j => ?_, ht.2⟩
      by_cases hj : j = t
      · exact hj.symm ▸ ht.1
      · simpa [f, hj] using h j
  rw [he, Fintype.card_piFinset, ← prod_erase_mul _ _ (mem_univ t)]
  have h : (∏ j ∈ univ.erase t, (f j).card) = A.card^k := by
    calc
      _ = ∏ _j ∈ univ.erase t, A.card :=
        prod_congr rfl fun j hj => by simp [f, (mem_erase.mp hj).1]
      _ = A.card^k := by simp
  rw [h, Nat.mul_comm]
  simp [f, freq]

variable [Fintype I]

def power (k : ℕ) (P : Finset (Family I)) : Family (Fin (k+1) × I) :=
  (P.biUnion (copies k)).image Function.uncurry

omit [Fintype I] in
theorem uncurry_inj (k : ℕ) :
    Function.Injective (Function.uncurry : (Fin (k+1) → I → Bool) → Fin (k+1) × I → Bool) := by
  intro f g h
  exact funext fun i => funext fun j => congrFun h (i,j)

def Compatible (P : Finset (Family I)) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, ∃ C ∈ P, ∀ x ∈ A, ∀ y ∈ B, join x y ∈ C

theorem power_closed {P : Finset (Family I)} (hP : Compatible P) (k : ℕ) :
    ∀ x ∈ power k P, ∀ y ∈ power k P, join x y ∈ power k P := by
  intro x hx y hy
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
  obtain ⟨A,hA,hf⟩ := mem_biUnion.mp hf
  obtain ⟨B,hB,hg⟩ := mem_biUnion.mp hg
  obtain ⟨C,hC,h⟩ := hP _ hA _ hB
  refine mem_image.mpr ⟨fun i => join (f i) (g i),mem_biUnion.mpr ⟨C,hC,?_⟩,rfl⟩
  exact Fintype.mem_piFinset.mpr fun i =>
    h _ (Fintype.mem_piFinset.mp hf i) _ (Fintype.mem_piFinset.mp hg i)

theorem power_nonempty {P : Finset (Family I)}
    (hP : ∃ A ∈ P, ∃ x ∈ A, ∃ i, x i = true) (k : ℕ) :
    ∃ y ∈ power k P, ∃ j, y j = true := by
  obtain ⟨A,hA,x,hx,i,hi⟩ := hP
  exact ⟨Function.uncurry (fun _ => x), mem_image.mpr ⟨_,mem_biUnion.mpr
    ⟨A,hA,Fintype.mem_piFinset.mpr fun _ => hx⟩, rfl⟩, (0,i), hi⟩

def big (P : Finset (Family I)) (n : ℕ) := P.filter fun A => A.card = n + 1

def small (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :=
  (univ : Finset (Family I)).filter fun A => A.card ≤ n

variable {P : Finset (Family I)} {n : ℕ}

theorem power_lower [DecidableEq I] (P : Finset (Family I)) (n k : ℕ) :
    (big P n).card * (n+1)^(k+1) ≤ (power k P).card +
      (big P n).card * (small I n).card * n^(k+1) := by
  let H := (small I n).biUnion (copies k)
  let f := fun A : Family I => copies k A \ H
  have hH : H.card ≤ (small I n).card * n^(k+1) := by
    apply card_biUnion_le_card_mul
    intro A hA
    rw [copies_card]
    exact Nat.pow_le_pow_left (mem_filter.mp hA).2 _
  have hd : (↑(big P n) : Set (Family I)).PairwiseDisjoint f := by
    intro A hA B hB hne
    rw [Function.onFun, disjoint_left]
    intro x hx hy
    have ha := (mem_filter.mp hA).2
    have hb := (mem_filter.mp hB).2
    have hsize : (A ∩ B).card ≤ n := by
      by_contra! h
      exact hne ((eq_of_subset_of_card_le inter_subset_left (by omega :
        A.card ≤ (A ∩ B).card)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega)))
    apply (mem_sdiff.mp hx).2
    refine mem_biUnion.mpr ⟨A ∩ B,mem_filter.mpr ⟨mem_univ _, hsize⟩,?_⟩
    exact Fintype.mem_piFinset.mpr fun t => mem_inter.mpr
      ⟨Fintype.mem_piFinset.mp (mem_sdiff.mp hx).1 t,
       Fintype.mem_piFinset.mp (mem_sdiff.mp hy).1 t⟩
  have hs : ((big P n).biUnion f).card ≤ (power k P).card := by
    rw [power, card_image_of_injective _ (uncurry_inj _)]
    apply card_le_card
    intro x hx
    obtain ⟨A,hA,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨A,(mem_filter.mp hA).1,(mem_sdiff.mp hx).1⟩
  have hi (A : Family I) (hA : A ∈ big P n) :
      (n+1)^(k+1) ≤ (f A).card + H.card := by
    rw [← (mem_filter.mp hA).2, ← copies_card]
    exact card_le_card_sdiff_add_card
  have hz := sum_le_sum hi
  rw [sum_const, Nat.nsmul_eq_mul, sum_add_distrib, ← card_biUnion hd, sum_const,
    Nat.nsmul_eq_mul] at hz
  rw [Nat.mul_assoc (big P n).card]
  exact hz.trans (Nat.add_le_add hs (Nat.mul_le_mul_left _ hH))

theorem power_upper (hn : ∀ A ∈ P, A.card ≤ n + 1)
    (k : ℕ) (t : Fin (k+1)) (i : I) :
    freq (power k P) (t,i) ≤ (∑ A ∈ big P n, freq A i) * (n+1)^k +
      P.card * n^(k+1) := by
  rw [freq, power, filter_image, card_image_of_injective _ (uncurry_inj _), filter_biUnion]
  apply card_biUnion_le.trans
  change ∑ A ∈ P, ((copies k A).filter fun x => x t i = true).card ≤ _
  rw [← sum_filter_add_sum_filter_not P (fun A => A.card = n + 1)]
  apply Nat.add_le_add
  · rw [sum_mul]
    exact sum_le_sum fun A hA => by rw [copies_freq, (mem_filter.mp hA).2]
  · apply le_trans _ (Nat.mul_le_mul_right _
      (card_filter_le P (fun A => ¬ A.card = n+1)))
    rw [← Nat.nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro A hA
    apply (card_filter_le _ _).trans
    rw [copies_card]
    have he := hn A (mem_filter.mp hA).1
    have hne := (mem_filter.mp hA).2
    exact Nat.pow_le_pow_left (by omega) _

/-- Transfer any universal rational frequency bound to the uniform
mixture of the maximum-cardinality classes of a compatible cover. -/
theorem Bound.transfer [DecidableEq I] {c d : ℕ} (h : Bound c d)
    (hp : Compatible P) (hu : ∃ A ∈ P, ∃ x ∈ A, ∃ i, x i = true)
    (hn : ∀ A ∈ P, A.card ≤ n + 1) :
    ∃ i, c * (big P n).card * (n+1) ≤ d * ∑ A ∈ big P n, freq A i := by
  let M := (c * (big P n).card * (small I n).card + d * P.card) * n
  obtain ⟨k,hk⟩ := gap n M
  obtain ⟨⟨t,i⟩,hi⟩ := h _ (power k P) (power_nonempty hu k) (power_closed hp k)
  refine ⟨i, ?_⟩
  have lo := Nat.mul_le_mul_left c (power_lower P n k)
  have up := Nat.mul_le_mul_left d (power_upper hn k t i)
  have endpt :
      (c * (big P n).card * (n+1)) * (n+1)^k ≤
      (d * ∑ A ∈ big P n, freq A i) * (n+1)^k + M * n^k := by
    unfold M
    simp only [pow_succ] at lo up
    linarith only [lo, hi, up]
  by_contra! hbad
  have he := Nat.mul_le_mul_right ((n+1)^k) hbad
  rw [Nat.succ_mul] at he
  omega

end StrictMajority
