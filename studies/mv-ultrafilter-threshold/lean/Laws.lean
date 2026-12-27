import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The standard MV-chain, with exact negation and an additive tolerance. -/

noncomputable section
namespace MVRepair
open Set
open scoped Classical

abbrev Vote (I : Type*) := I → ℝ
abbrev Rule (I : Type*) := Vote I → ℝ

variable {I : Type*}

def Good (x : Vote I) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def flipV (x : Vote I) : Vote I := fun i => 1 - x i

def plusV (x y : Vote I) : Vote I := fun i => min 1 (x i + y i)

def mark (A : Set I) : Vote I := fun i => if i ∈ A then 1 else 0

def Approx (f : Rule I) (d : ℝ) : Prop :=
  0 ≤ d ∧ f (fun _ => 0) = 0 ∧
    (∀ x, Good x → 0 ≤ f x ∧ f x ≤ 1) ∧
    (∀ x, Good x → f (flipV x) = 1 - f x) ∧
    (∀ x y, Good x → Good y → |f (plusV x y) - min 1 (f x + f y)| ≤ d)

def Split (f : Rule I) (e : ℝ) : Prop :=
  ∀ A, f (mark A) ≤ e ∨ 1 - e ≤ f (mark A)

def Close (f g : Rule I) (r : ℝ) : Prop :=
  ∀ x, Good x → |f x - g x| ≤ r

theorem good_mark (A : Set I) : Good (mark A) := by
  intro i
  unfold mark
  split <;> norm_num

theorem good_flip {x : Vote I} (hx : Good x) : Good (flipV x) := by
  intro i
  obtain ⟨h,k⟩ := hx i
  unfold flipV
  constructor <;> linarith

theorem flip_flip (x : Vote I) : flipV (flipV x) = x := by
  funext i
  simp [flipV]

theorem good_plus {x y : Vote I} (hx : Good x) (hy : Good y) : Good (plusV x y) := by
  intro i
  exact ⟨le_min zero_le_one (add_nonneg (hx i).1 (hy i).1), min_le_left _ _⟩

theorem mark_compl (A : Set I) : mark Aᶜ = flipV (mark A) := by
  funext i
  by_cases hi : i ∈ A <;> simp [mark,flipV,hi]

theorem mark_union (A B : Set I) : mark (A ∪ B) = plusV (mark A) (mark B) := by
  funext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> norm_num [mark,plusV,ha,hb]

variable {f : Rule I} {d : ℝ}

theorem mark_zero (h : Approx f d) : f (mark ∅) = 0 := by
  rw [show mark (∅ : Set I) = (fun _ => 0) by funext i; simp [mark]]
  exact h.2.1

theorem complement (h : Approx f d) (A : Set I) : f (mark Aᶜ) = 1 - f (mark A) := by
  rw [mark_compl,h.2.2.2.1 _ (good_mark _)]

theorem mark_one (h : Approx f d) : f (mark univ) = 1 := by
  simpa [mark_zero h] using complement h ∅

theorem binary_split (h : Approx f d) : Split f d := by
  intro A
  have hc := h.2.2.2.2 _ _ (good_mark A) (good_mark A)
  rw [← mark_union, union_self] at hc
  rcases le_total 1 (f (mark A) + f (mark A)) with hle|hle
  · rw [min_eq_left hle] at hc
    exact Or.inr (by linarith [(abs_le.mp hc).1])
  · rw [min_eq_right hle] at hc
    exact Or.inl (by linarith [(abs_le.mp hc).1])

theorem union_bound (h : Approx f d) (A B : Set I) :
    f (mark (A ∪ B)) ≤ f (mark A) + f (mark B) + d := by
  have hc := h.2.2.2.2 _ _ (good_mark A) (good_mark B)
  rw [mark_union]
  linarith only [(abs_le.mp hc).2, min_le_right 1 (f (mark A) + f (mark B))]

theorem absorbed (h : Approx f d) {A : Set I} {x : Vote I} (hx : Good x)
    (ha : f (mark A) + d < 1) (hs : ∀ i ∉ A, x i = 0) : f x ≤ d := by
  have he : plusV (mark A) x = mark A := by
    funext i
    by_cases hi : i ∈ A
    · simp [plusV,mark,hi,(hx i).1]
    · simp [plusV,mark,hi,hs i hi]
  have hc := h.2.2.2.2 _ _ (good_mark A) hx
  rw [he] at hc
  rcases le_total 1 (f (mark A) + f x) with hle|hle
  · rw [min_eq_left hle] at hc
    linarith [(abs_le.mp hc).1]
  · rw [min_eq_right hle] at hc
    linarith [(abs_le.mp hc).1]

end MVRepair
