import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.Lattice

/-! Normalized Taylor weights for extrapolation at zero. -/

noncomputable section
namespace Stencil
open Finset

abbrev Nodes (I : Type*) := I → ℝ

variable {I : Type*} [Fintype I] [LinearOrder I]

def Grid (x : Nodes I) : Prop := StrictMono x ∧ ∀ i, 0 < x i ∧ x i ≤ 1

def others (i : I) : Finset I := univ.erase i

def choices (k : ℕ) (i : I) : Finset (Finset I) :=
  (others i).powersetCard (Fintype.card I - (k+1))

def gap (x : Nodes I) (i j : I) : ℝ := |x i-x j|

def den (x : Nodes I) (i : I) : ℝ := ∏ j ∈ others i, gap x i j

def term (x : Nodes I) (i : I) (s : Finset I) : ℝ :=
  (∏ j ∈ s, x j) / den x i

def row (k : ℕ) (x : Nodes I) (i : I) : ℝ := ∑ s ∈ choices k i, term x i s

def cost (k : ℕ) (x : Nodes I) : ℝ := ∑ i, row k x i

variable {x : Nodes I} {i j : I} {k : ℕ}

theorem other_iff : j ∈ others i ↔ j ≠ i := by simp [others]

theorem choices_exist (hk : k < Fintype.card I) (i : I) : (choices k i).Nonempty := by
  rw [choices,powersetCard_nonempty,others,card_erase_of_mem (mem_univ i),card_univ]
  omega

omit [Fintype I] in
theorem gap_pos (hx : Grid x) (h : i ≠ j) : 0 < gap x i j :=
  abs_pos.mpr (sub_ne_zero.mpr (hx.1.injective.ne h))

omit [Fintype I] in
theorem gap_max (hx : Grid x) (i j : I) : gap x i j ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := hx.2 i
  obtain ⟨h₃,h₄⟩ := hx.2 j
  rw [gap,abs_le]
  constructor <;> linarith

theorem den_pos (hx : Grid x) (i : I) : 0 < den x i :=
  prod_pos fun _ hj => gap_pos hx (other_iff.mp hj).symm

theorem term_pos (hx : Grid x) (i : I) (s : Finset I) : 0 < term x i s :=
  div_pos (prod_pos fun j _ => (hx.2 j).1) (den_pos hx _)

theorem row_nonneg (hx : Grid x) (i : I) (k : ℕ) : 0 ≤ row k x i :=
  sum_nonneg fun _ _ => (term_pos hx _ _).le

theorem le_row (hx : Grid x) {s : Finset I} (hs : s ∈ choices k i) :
    term x i s ≤ row k x i :=
  single_le_sum (f := term x i) (fun _ _ => (term_pos hx _ _).le) hs

theorem le_cost (hx : Grid x) (i : I) (k : ℕ) : row k x i ≤ cost k x :=
  single_le_sum (f := row k x) (fun _ _ => row_nonneg hx _ _) (mem_univ i)

theorem row_floor (hx : Grid x) (hk : k < Fintype.card I) (hi : ∀ j, i ≤ j) :
    1 ≤ row k x i := by
  obtain ⟨s,hs⟩ := choices_exist hk i
  apply le_trans _ (le_row hx hs)
  rw [term,le_div_iff₀ (den_pos hx i),one_mul]
  have ht : s ⊆ others i := (mem_powersetCard.mp hs).1
  apply le_trans _ (prod_le_prod_of_subset_of_le_one₀ ht
    (fun j _ => (hx.2 j).1.le) (fun j _ _ => (hx.2 j).2))
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro j _
  rw [gap,abs_of_nonpos (sub_nonpos.mpr (hx.1.monotone (hi j)))]
  linarith [(hx.2 i).1]

theorem spacing_cost (hx : Grid x) (hk : k < Fintype.card I) {L : ℝ}
    (hl : ∀ j, L ≤ x j) (hp : 0 < L) (hij : i ≠ j) :
    L^(Fintype.card I - (k+1)) ≤ cost k x * gap x i j := by
  obtain ⟨s,hs⟩ := choices_exist hk i
  have hn := (mem_powersetCard.mp hs).2
  have hh := (le_row hx hs).trans (le_cost hx i k)
  rw [term,div_le_iff₀ (den_pos hx i)] at hh
  have hg : den x i ≤ gap x i j := by
    have hs' : ({j} : Finset I) ⊆ others i := singleton_subset_iff.mpr (other_iff.mpr hij.symm)
    have ht := prod_le_prod_of_subset_of_le_one₀ (f := gap x i) hs'
      (fun _ _ => abs_nonneg _) (fun _ _ _ => gap_max hx _ _)
    simpa [den] using ht
  have he := prod_le_prod₀ (s := s) (fun _ _ => hp.le) (fun j _ => hl j)
  rw [prod_const,hn] at he
  exact (he.trans hh).trans (mul_le_mul_of_nonneg_left hg
    ((row_nonneg hx i k).trans (le_cost hx i k)))

end Stencil
