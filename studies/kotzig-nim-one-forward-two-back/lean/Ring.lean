import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace Kotzig
open Finset
noncomputable section
open scoped Classical

variable {n m a b k d : ℕ} {w v : List Bool}

/-- Locations are numbered clockwise. The set U consists of the unvisited locations. -/
def Legal (n a b i : ℕ) (U : Finset ℕ) (j : ℕ) : Prop :=
  j ∈ U ∧ (j = (i+a)%n ∨ j = (i+b)%n)

def Lost (n a b i : ℕ) (U : Finset ℕ) : Prop :=
  ∀ j, Legal n a b i U j → ¬ Lost n a b j (U.erase j)
termination_by U.card
decreasing_by exact card_erase_lt_of_mem (show Legal _ _ _ _ _ _ by assumption).1

/-- Vertex zero is already occupied at the outset. -/
def Gamma (a b n : ℕ) : Prop := Lost n a b 0 ((range n).erase 0)

def Shift (d : ℕ) (w v : List Bool) : Prop :=
  ∃ L R : List Bool, d = L.length+1 ∧ w = L ++ true :: R ∧ v = R ++ false :: L

def Step (w v : List Bool) : Prop := Shift 1 w v ∨ Shift (w.length-1) w v

theorem Shift.len (h : Shift d w v) : v.length = w.length := by
  obtain ⟨L,R,_,rfl,rfl⟩ := h
  simp only [List.length_append,List.length_cons]
  omega

theorem Shift.lt (h : Shift d w v) : v.count true < w.count true := by
  obtain ⟨L,R,_,rfl,rfl⟩ := h
  simp
  omega

theorem Shift.reverse (h : Shift d w v) :
    Shift (w.length+1-d) w.reverse v.reverse := by
  obtain ⟨L,R,rfl,rfl,rfl⟩ := h
  exact ⟨R.reverse,L.reverse, by simp, by simp, by simp⟩

theorem Step.lt (h : Step w v) : v.count true < w.count true := by
  exact h.elim Shift.lt Shift.lt

def P (w : List Bool) : Prop := ∀ v, Step w v → ¬ P v
termination_by w.count true
decreasing_by exact Step.lt (by assumption)

theorem p_iff : P w ↔ ∀ v, Step w v → ¬ P v := by rw [P]

theorem one_iff {c : Bool} : Shift 1 (c :: w) v ↔ c = true ∧ v = w ++ [false] := by
  constructor
  · rintro ⟨L,R,d,e,rfl⟩
    obtain rfl : L = [] := by simpa using d.symm
    simp at e
    exact ⟨e.1,by rw [e.2]⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨[],w,rfl,rfl,rfl⟩

theorem back_iff {c u : Bool} :
    Shift ((w ++ [c,u]).length-1) (w ++ [c,u]) v ↔
      c = true ∧ v = u :: false :: w := by
  constructor
  · rintro ⟨L,R,d,e,rfl⟩
    have l : w.length = L.length := by simp at d; omega
    obtain ⟨rfl,e⟩ := List.append_inj e l
    simp at e
    exact ⟨e.1,by rw [← e.2];rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨w,[u],by simp,rfl,rfl⟩

theorem p_rules {f c z : Bool} {B L : List Bool}
    (a : w = f :: B) (b : w = L ++ [c,z]) :
    P w ↔ (f = true → ¬ P (B ++ [false])) ∧
      (c = true → ¬ P (z :: false :: L)) := by
  rw [p_iff]
  have h (v : List Bool) : Step w v ↔
      (f = true ∧ v = B ++ [false]) ∨ (c = true ∧ v = z :: false :: L) := by
    unfold Step
    exact or_congr (a ▸ one_iff) (b ▸ back_iff)
  simp only [h]
  grind

end
end Kotzig
