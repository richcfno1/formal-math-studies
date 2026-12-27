import Stars
import Gadgets
import SharpTransfer

namespace SpanScale
variable {X Y : Type} {D : MatrixOn X} {d L U : MatrixOn Y}

/-- Standard finite sup-distance formulation, with a coordinate witnessing each lower bound. -/
theorem sup_version (hu : Law U) :
    Fits D L U ↔ ∃ F : Y → X → ℝ, (∀ a, Tight D (F a)) ∧
      (∀ a b x, |F a x - F b x| ≤ U a b) ∧
      ∀ a b, ∃ x, L a b ≤ |F a x - F b x| := by
  constructor
  · rintro ⟨F,ht,hb,hl⟩
    refine ⟨F,ht,fun a b x => abs_le.mpr ?_,fun a b => ?_⟩
    · constructor <;> linarith [hb a b x,hb b a x,hu.symm a b]
    · obtain ⟨x,hx⟩ := hl a b
      exact ⟨x,by linarith [neg_le_abs (F a x - F b x)]⟩
  · rintro ⟨F,ht,hb,hl⟩
    refine ⟨F,ht,fun a b x => ?_,fun a b => ?_⟩
    · linarith [(abs_le.mp (hb a b x)).2]
    · obtain ⟨x,hx⟩ := hl a b
      rcases le_abs.mp hx with h|h
      · exact reverse_witness (ht b) (ht a) ⟨x,by linarith⟩
      · exact ⟨x,by linarith⟩

variable [Fintype X] [Fintype Y] [Nonempty Y]

theorem embedding_test (hd : Law D) (hu : Law U) :
    Fits D L U ↔ ∃ x : Pin Y → X, ∀ i, close (gain D L U x) itinerary i i ≤ 0 := by
  rw [pin_test hd hu]
  exact exists_congr fun x => (dual hd hu).trans
    (potential_test _ (s := itinerary) (by simp [itinerary]))

theorem tree_alternatives [Nonempty X] (hd : Law D) (ht : TreeLaw D) (hy : Law d)
    (hl : Leaves d 0) (h3 : Three Y) :
    (Star d ∧ ∃ R, 0 ≤ R ∧ ∀ s, 0 ≤ s → (Embeds D d s ↔ s ≤ R)) ∨
    (¬Star d ∧ ∃ S : Finset ℝ, ∀ s, s ∈ S ↔ 0 < s ∧ Embeds D d s) := by
  by_cases h : Star d
  · exact Or.inl ⟨h,interval_star hd ht hy hl h⟩
  obtain ⟨S,_,hs⟩ := finite_nonstar hd ht hy hl h3 h
  exact Or.inr ⟨h,S,hs⟩

theorem quartet_not_star : ¬ Star quartet := by
  rintro ⟨w,_,h⟩
  have e1 := h (false,false) (false,true) (by decide)
  have e2 := h (true,false) (true,true) (by decide)
  have e3 := h (false,false) (true,false) (by decide)
  have e4 := h (false,true) (true,true) (by decide)
  norm_num [quartet] at e1 e2 e3 e4
  linarith

end SpanScale
