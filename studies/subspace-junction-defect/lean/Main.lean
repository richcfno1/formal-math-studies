import Section
import HellyBridge
import Repair


noncomputable section
namespace Junction
open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}


/-- All nonnegative capacity patterns occur, over every field. -/
theorem frame_exists (k o b c : ℤ) (hk : 0 ≤ k) (ho : 0 ≤ o) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : rk (⊤ : Submodule K V) = k+o+b+c) :
    ∃ B C : Submodule K V, frame B C = ⟨k,o,b,c,0⟩ := by
  have h1 : Fits (⊤ : Submodule K V) ⊤ (core (k+b)) := by
    simp only [Fits, Good, Below, frame, core, inf_idem, sup_idem]
    omega
  obtain ⟨B, hB⟩ := realized_iff.mpr h1
  have e1 := profile_size ⊤ ⊤ B
  rw [hB] at e1
  simp only [size, core] at e1
  have h2 : Fits B B ⟨k,c,0,0,0⟩ := by
    simp only [Fits, Good, Below, frame, inf_idem, sup_idem]
    omega
  obtain ⟨C, hC⟩ := realized_iff.mpr h2
  have e2 := profile_size B B C
  rw [hC] at e2
  simp only [size] at e2
  have e3 := congrArg Shape.k hC
  simp only [profile, inf_idem, inf_comm C B] at e3
  have := rk_mod B C
  refine ⟨B, C, ?_⟩
  apply shape_ext <;> simp only [frame] <;> omega

/-- A minimal failure of global distance preservation. -/
theorem three_space (hd : rk (⊤ : Submodule K V) = 3) :
    ∃ B C : Submodule K V, ¬ ∃ F, Selection B C F ∧ Isometric B C F := by
  obtain ⟨B, C, h⟩ := frame_exists 0 0 2 1 (by decide) (by decide) (by decide) (by decide) hd
  exact ⟨B, C, by rw [global_section, h]; decide⟩

/-- The upper bound four is needed, even where a global section exists. -/
theorem four_space (hd : rk (⊤ : Submodule K V) = 4) :
    ∃ B C : Submodule K V, (∃ F, Selection B C F ∧ Isometric B C F) ∧
    ∃ (s : Finset (Fin 4)) (P : Fin 4 → Shape), s.card = 4 ∧
      (∀ i, Fits B C (P i) ∧ (P i).d = 0) ∧
      ¬ Shared B C P s 1 ∧ ∀ u, u ⊂ s → Shared B C P u 1 := by
  obtain ⟨B, C, h⟩ := frame_exists 1 1 1 1 (by decide) (by decide) (by decide) (by decide) hd
  obtain ⟨s, P, e, hs⟩ := threshold_witness B C (t := 1) (by decide) (by rw [frame_size, hd]; decide)
  rw [h] at e
  exact ⟨B, C, by rw [global_section, h]; decide, s, P, e.trans (by decide), hs⟩

/-- An increase blocked only by an insertion constraint. -/
theorem asymmetric_example :
    ¬ Window ⟨0,0,3,3,0⟩ ⟨0,0,0,2,0⟩ 2 0 1 ∧
    RankedWindow ⟨0,0,3,3,0⟩ ⟨0,0,0,2,0⟩ 1 1 2 1 ∧
    ¬ RankedWindow ⟨0,0,3,3,0⟩ ⟨0,0,0,2,0⟩ 1 1 2 2 := by
  unfold RankedWindow Window size
  decide

end Junction
