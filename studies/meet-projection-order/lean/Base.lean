import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Projected increasing tests on a finite Boolean lattice -/

namespace MeetProjection
open Finset

variable {ι : Type} [DecidableEq ι]

def Stable (D F : Finset (Finset ι)) : Prop :=
  ∀ z ∈ D, ∀ x ∈ F, z ∩ x ∈ D

def Admissible (D F : Finset (Finset ι)) (A : Finset ι) : Prop :=
  ∀ z ∈ D, ∀ x ∈ F, z ∩ A ⊆ x ∩ A → z ∪ x ∈ F

/-- Hit each difference associated with a missing union. -/
def Hits (D F : Finset (Finset ι)) (A : Finset ι) : Prop :=
  ∀ z ∈ D, ∀ x ∈ F, z ∪ x ∉ F → ∃ i ∈ A, i ∈ z ∧ i ∉ x

theorem admissible_iff_hits (D F : Finset (Finset ι)) (A : Finset ι) :
    Admissible D F A ↔ Hits D F A := by
  constructor
  · intro h z hz x hx hbad
    by_contra hmiss
    refine hbad (h z hz x hx ?_)
    intro i hi
    obtain ⟨hiz, hia⟩ := mem_inter.mp hi
    refine mem_inter.mpr ⟨?_, hia⟩
    by_contra hn
    exact hmiss ⟨i, hia, hiz, hn⟩
  · intro h z hz x hx hs
    by_contra hbad
    obtain ⟨i, hia, hiz, hn⟩ := h z hz x hx hbad
    exact hn (mem_inter.mp (hs (mem_inter.mpr ⟨hiz, hia⟩))).1

def meetFamily (F G : Finset (Finset ι)) : Finset (Finset ι) :=
  F.biUnion fun x => G.image (fun y => x ∩ y)

theorem mem_meetFamily {F G : Finset (Finset ι)} {z : Finset ι} :
    z ∈ meetFamily F G ↔ ∃ x ∈ F, ∃ y ∈ G, x ∩ y = z := by
  simp only [meetFamily, mem_biUnion, mem_image]

theorem meetFamily_comm (F G : Finset (Finset ι)) :
    meetFamily F G = meetFamily G F := by
  ext z
  simp only [mem_meetFamily]
  constructor <;> rintro ⟨x, hx, y, hy, rfl⟩ <;> exact ⟨y, hy, x, hx, inter_comm y x⟩

theorem stable_meetFamily (F G : Finset (Finset ι)) (hF : Stable F F) :
    Stable (meetFamily F G) F := by
  intro z hz t ht
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_meetFamily.mp hz
  exact mem_meetFamily.mpr ⟨x ∩ t, hF _ hx _ ht, y, hy, by
    rw [inter_assoc, inter_comm t, ← inter_assoc]⟩

/-- Constant mass on each input row, zero elsewhere. -/
def flat (F : Finset (Finset ι)) (c : ℝ) (x : Finset ι) : ℝ :=
  if x ∈ F then c else 0

/-- Antitonicity is imposed only within the output family. -/
def FallsOn (D : Finset (Finset ι)) (r : Finset ι → ℝ) : Prop :=
  (∀ z ∉ D, r z = 0) ∧ ∀ z ∈ D, ∀ w ∈ D, w ⊆ z → r z ≤ r w

variable [Fintype ι]

def Below (r p : Finset ι → ℝ) : Prop :=
  ∀ f : Finset ι → ℝ, (∀ x, 0 ≤ f x) → Monotone f → (∑ x, r x * f x) ≤ ∑ x, p x * f x

def BelowOn (A : Finset ι) (r p : Finset ι → ℝ) : Prop :=
  ∀ f : Finset ι → ℝ, (∀ x, 0 ≤ f x) → Monotone f →
    (∑ x, r x * f (x ∩ A)) ≤ ∑ x, p x * f (x ∩ A)

theorem restrict_test (A : Finset ι) {r p : Finset ι → ℝ} (h : Below r p) :
    BelowOn A r p := by
  intro f hf hm
  exact h (fun x => f (x ∩ A)) (fun _ => hf _) fun _ _ hxy =>
    hm (inter_subset_inter hxy (Subset.refl A))

end MeetProjection
