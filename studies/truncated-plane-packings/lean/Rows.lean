import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Rows, vertices and incidence identities

A row is a tuple with one entry in each part. A vertex is the pair
of a part and one symbol. The same symbol can occur in different parts.
-/

namespace PlanePack
open Finset

noncomputable section

variable {D V : Type} [DecidableEq V]
  {q : ℕ} {F G : Finset (D → V)} {x y : D → V} {i j : D} {v : V}

def slice (F : Finset (D → V)) (i : D) (v : V) : Finset (D → V) :=
  F.filter fun x => x i = v

def side (F : Finset (D → V)) (i : D) : Finset V := F.image fun x => x i

def deg (F : Finset (D → V)) (i : D) (v : V) : ℝ := (slice F i v).card

def load (F : Finset (D → V)) (w : (D → V) → ℝ) (i : D) (v : V) : ℝ :=
  ∑ x ∈ slice F i v, w x

variable [Fintype D]

def score (h : D → V → ℝ) (x : D → V) : ℝ := ∑ i, h i (x i)

def Linear (F : Finset (D → V)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∃! i, x i = y i

def Star (F : Finset (D → V)) : Prop := ∃ i v, ∀ x ∈ F, x i = v

structure Family (q : ℕ) (F : Finset (D → V)) : Prop where
  order : 2 ≤ q
  dim : Fintype.card D = q+1
  one : Linear F
  bound : ∀ i v, deg F i v ≤ q

def Plane (q : ℕ) (F : Finset (D → V)) : Prop := Family q F ∧ F.card = q^2

def Packing (F : Finset (D → V)) (w : (D → V) → ℝ) : Prop :=
  (∀ x ∈ F, 0 ≤ w x) ∧ ∀ i v, load F w i v ≤ 1

def Exact (F : Finset (D → V)) (r : ℝ) : Prop :=
  (∀ w, Packing F w → ∑ x ∈ F, w x ≤ r) ∧ ∃ w, Packing F w ∧ ∑ x ∈ F, w x = r

omit [Fintype D] in
section
@[simp] theorem mem_slice : x ∈ slice F i v ↔ x ∈ F ∧ x i = v := by simp [slice]

theorem slice_subset : slice F i v ⊆ F := filter_subset _ _

theorem in_side (hx : x ∈ F) (i : D) : x i ∈ side F i := mem_image_of_mem _ hx

theorem side_witness (hv : v ∈ side F i) : ∃ x ∈ F, x i = v := mem_image.mp hv

theorem load_if (F : Finset (D → V)) (w : (D → V) → ℝ) (i : D) (v : V) :
    load F w i v = ∑ x ∈ F, if x i = v then w x else 0 := by rw [load,slice,sum_filter]

theorem load_const (F : Finset (D → V)) (c : ℝ) (i : D) (v : V) :
    load F (fun _ => c) i v = deg F i v * c := by simp [load,deg,nsmul_eq_mul]

theorem deg_if (F : Finset (D → V)) (i : D) (v : V) :
    deg F i v = ∑ x ∈ F, if x i = v then (1:ℝ) else 0 := by
  simpa [load_const] using load_if F (fun _ => 1) i v

theorem deg_pos (hv : v ∈ side F i) : 1 ≤ deg F i v := by
  obtain ⟨x,hx,he⟩ := side_witness hv
  unfold deg
  exact_mod_cast show 1 ≤ (slice F i v).card from card_pos.mpr ⟨x,mem_slice.mpr ⟨hx,he⟩⟩

theorem deg_nonneg (F : Finset (D → V)) (i : D) (v : V) : 0 ≤ deg F i v :=
  Nat.cast_nonneg _

theorem side_sum (F : Finset (D → V)) (w : (D → V) → ℝ) (i : D) :
    ∑ v ∈ side F i, load F w i v = ∑ x ∈ F, w x := by
  simp_rw [load_if]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  simp [in_side hx]

theorem deg_sum (F : Finset (D → V)) (i : D) :
    ∑ v ∈ side F i, deg F i v = F.card := by
  simpa [load_const,nsmul_eq_mul] using side_sum F (fun _ => 1) i

theorem side_pair (F : Finset (D → V)) (w : (D → V) → ℝ) (i : D) (h : V → ℝ) :
    ∑ v ∈ side F i, load F w i v * h v = ∑ x ∈ F, w x * h (x i) := by
  simp_rw [load_if,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  simp [ite_mul,in_side hx]

end

theorem pair_sum (F : Finset (D → V)) (h : D → V → ℝ) :
    ∑ i, ∑ v ∈ side F i, deg F i v * h i v = ∑ x ∈ F, score h x := by
  have he (i : D) : ∑ v ∈ side F i, deg F i v * h i v = ∑ x ∈ F, h i (x i) := by
    simpa [load_const] using side_pair F (fun _ => 1) i (h i)
  simp_rw [he,score]
  exact sum_comm

theorem collision (hl : Linear F) (hx : x ∈ F) (hy : y ∈ F) (hn : i ≠ j)
    (hi : x i = y i) (hj : x j = y j) : x = y := by
  by_contra h
  exact hn ((hl x hx y hy h).unique hi hj)

theorem color_sum (hl : Linear F) (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y)
    (c : ℝ) : (∑ i, if x i = y i then c else 0) = c := by
  obtain ⟨i,hi,h⟩ := hl x hx y hy hne
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hne => ite_eq_right fun e => hne (h j e)),
    ite_eq_left hi]

/-- A row against any subfamily, also when that row is absent. -/
theorem scan (hf : Family q F) (hg : G ⊆ F) (hx : x ∈ F) (w : (D → V) → ℝ) :
    score (load G w) x = ∑ y ∈ G, w y + if x ∈ G then q*w x else 0 := by
  simp only [score,load_if]
  rw [sum_comm]
  have hp (y : D → V) (hy : y ∈ G) :
      (∑ i, if y i = x i then w y else 0) = w y + if y = x then q*w x else 0 := by
    by_cases hn : y = x
    · subst y
      simp [nsmul_eq_mul,hf.dim]
      ring
    · rw [color_sum hf.one (hg hy) hx hn,ite_eq_right hn,add_zero]
  rw [sum_congr rfl hp,sum_add_distrib]
  simp

theorem count_scan (hf : Family q F) (hg : G ⊆ F) (hx : x ∈ F) :
    score (deg G) x = G.card + if x ∈ G then (q:ℝ) else 0 := by
  have hl : load G (fun _ => 1) = deg G := by funext i v; simp [load_const]
  simpa [hl,nsmul_eq_mul] using scan hf hg hx (fun _ => 1)

theorem degree_bound [DecidableEq D] (hd : Fintype.card D = q+1) (hl : Linear F)
    (hs : ¬Star F) (i : D) (v : V) : deg F i v ≤ q := by
  unfold Star at hs
  push Not at hs
  obtain ⟨y,hy,hn⟩ := hs i v
  have hex (x : D → V) (hx : x ∈ slice F i v) : ∃ j, x j = y j ∧ j ≠ i := by
    obtain ⟨hx,he⟩ := mem_slice.mp hx
    have hne : x ≠ y := by rintro rfl; exact hn he
    obtain ⟨j,hj,_⟩ := hl x hx y hy hne
    exact ⟨j,hj,by rintro rfl;exact hn (hj.symm.trans he)⟩
  have : Nonempty D := ⟨i⟩
  choose! f hf using hex
  have hi : Set.InjOn f (slice F i v) := by
    intro x hx z hz h
    have he := (hf x hx).1
    rw [h] at he
    exact collision hl (mem_slice.mp hx).1 (mem_slice.mp hz).1 (hf z hz).2
      (he.trans (hf z hz).1.symm) ((mem_slice.mp hx).2.trans (mem_slice.mp hz).2.symm)
  have he := card_le_card_of_injOn f (t := univ.erase i) (fun x hx =>
    mem_erase.mpr ⟨(hf x hx).2, mem_univ _⟩) hi
  rw [card_erase_of_mem (mem_univ i),card_univ,hd,Nat.add_sub_cancel] at he
  unfold deg
  exact_mod_cast he

theorem order_pos (hf : Family q F) : (0:ℝ) < q := by
  exact_mod_cast (show 0 < q by have := hf.order; omega)

theorem size_cap (hf : Family q F) : F.card ≤ q^2 := by
  rcases F.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  have hs := count_scan hf (Subset.refl F) hx
  rw [ite_eq_left hx,score] at hs
  have hm := sum_le_sum (s := univ) (fun i _ => hf.bound i (x i))
  rw [sum_const,card_univ,hf.dim,nsmul_eq_mul] at hm
  push_cast at hm
  have hh : (F.card:ℝ) ≤ (q:ℝ)^2 := by nlinarith
  exact_mod_cast hh

end
end PlanePack
