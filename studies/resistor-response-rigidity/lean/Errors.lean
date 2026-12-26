import Distance

/-! Exact correction radius with simultaneous erasures and arbitrary replacements. -/

namespace Shunt
open Finset
noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R]

def Confusable (a b : R → ℝ) (e f : ℕ) : Prop :=
  ∃ (E : Finset R) (y : R → ℝ), E.card ≤ e ∧
    (mismatches a y \ E).card ≤ f ∧ (mismatches b y \ E).card ≤ f

/-- A single record with up to e erasures and f errors can fit both models
exactly when the disagreement set can be covered by three budgets. -/
theorem confusable_iff (a b : R → ℝ) (e f : ℕ) :
    Confusable a b e f ↔ (mismatches a b).card ≤ e + 2*f := by
  constructor
  · rintro ⟨E,y,hE,ha,hb⟩
    have hs : mismatches a b ⊆ E ∪ ((mismatches a y \ E) ∪ (mismatches b y \ E)) := by
      intro i
      simp only [mismatch_mem,mem_union,mem_sdiff]
      grind
    have hc := (card_le_card hs).trans (card_union_le ..)
    have hu := card_union_le (mismatches a y \ E) (mismatches b y \ E)
    omega
  · intro h
    let T := mismatches a b
    obtain ⟨E,hE,hc⟩ := exists_subset_card_eq (min_le_right e T.card)
    obtain ⟨P,hP,hp⟩ := exists_subset_card_eq (min_le_right f (T \ E).card)
    let y := fun j => if j ∈ P then b j else a j
    refine ⟨E,y,by omega,?_,?_⟩
    · have hs : mismatches a y \ E ⊆ P := by
        intro j hj
        by_contra hn
        have hh := (mismatch_mem ..).mp (mem_sdiff.mp hj).1
        exact hh (by simp [y,hn])
      exact (card_le_card hs).trans (hp.trans_le (min_le_left ..))
    · have hs : mismatches b y \ E ⊆ (T \ E) \ P := by
        intro j hj
        obtain ⟨hj,he⟩ := mem_sdiff.mp hj
        rw [mismatch_mem] at hj
        have hn : j ∉ P := by intro he'; simp [y,he'] at hj
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mismatch_mem ..).mpr (by
          simpa [y,hn,ne_comm] using hj),he⟩,hn⟩
      apply (card_le_card hs).trans
      rw [card_sdiff_of_subset hP]
      rw [card_sdiff_of_subset hE] at hp ⊢
      change T.card ≤ _ at h
      omega

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The baseline and sparse binary stage are trusted. Only calibration
measurements can be erased or replaced. -/
def Corrects (G : R → V → ℝ) (e f : ℕ) :=
  ∀ A B : Net V, SparseMatch A B → Confusable (word A G) (word B G) e f → A = B

theorem correction_distance (G : R → V → ℝ) (e f : ℕ) :
    Corrects G e f ↔ Separated G (e + 2*f + 1) := by
  constructor
  · intro h A B hab hne
    exact Nat.succ_le_of_lt (lt_of_not_ge (fun h' =>
      hne (h A B hab ((confusable_iff ..).mpr h'))))
  · intro h A B hab hc
    by_contra hn
    have := h A B hab hn
    rw [confusable_iff] at hc
    omega

end
end Shunt
