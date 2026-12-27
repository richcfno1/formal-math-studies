import Certificates

/-! Finite deletion sets and an instance requiring three distinct sites. -/

namespace Recovery
open Finset
noncomputable section

variable {s d e b : Finset ℕ} {m n h k i j u v : ℕ}
variable {x δ y : ℕ → ℝ} {f g : ℝ → ℝ} {R t a z : ℝ}

theorem finite_deletions (hs : Sites s x) (he : Errors s δ) :
    Recover s x δ u v R ↔ ∀ d ⊆ s, #d ≤ u+v+v → Test (s \ d) x δ R := by
  rw [finite_test hs he]
  refine ⟨fun h d _ => h d,fun h d hd => ?_⟩
  have ht := h (s ∩ d) inter_subset_left ((card_le_card inter_subset_right).trans hd)
  rwa [show s \ (s ∩ d) = s \ d by ext i; simp] at ht

def three : Finset ℕ := {0,1,2}

def nodes (i : ℕ) : ℝ := if i = 0 then 0 else if i = 1 then 175/401 else 1

def widths (i : ℕ) : ℝ := if i = 1 then 75/401 else 0

def budget : ℝ := 100/401

theorem nodes_ok : Sites three nodes := by
  intro i _
  unfold UnitI nodes
  split
  · norm_num
  split <;> norm_num

theorem widths_ok : Errors three widths := by
  intro i _
  unfold widths
  split <;> norm_num

theorem all_active : active three widths budget = three := by
  ext i
  simp only [active,mem_filter]
  exact and_iff_left_of_imp fun _ => by unfold widths budget; split <;> norm_num

theorem triple_covered : Covered three nodes widths budget := by
  rw [covered_iff nodes_ok]
  refine ⟨⟨⟨0,by simp [three],by norm_num [nodes,widths,budget]⟩,
    2,by simp [three],by norm_num [nodes,widths,budget]⟩,?_⟩
  intro l r hs a _
  have hu := hs.union.trans all_active
  have h0 : 0 ∈ l := by
    have hh : 0 ∈ l ∪ r := by rw [hu];simp [three]
    rcases mem_union.mp hh with h0|h0
    · exact h0
    obtain ⟨i,hi⟩ := hs.left
    have hh' := hs.order _ hi _ h0
    norm_num [nodes] at hh'
    exact False.elim ((nodes_ok i (hs.low hi).1).1.not_gt hh')
  have h2 : 2 ∈ r := by
    have hh : 2 ∈ l ∪ r := by rw [hu];simp [three]
    rcases mem_union.mp hh with h2|h2
    · obtain ⟨j,hj⟩ := hs.right
      have hh' := hs.order _ h2 _ hj
      norm_num [nodes] at hh'
      exact False.elim ((nodes_ok j (hs.high hj).1).2.not_gt hh')
    exact h2
  have h1 : 1 ∈ l ∪ r := by rw [hu];simp [three]
  rcases mem_union.mp h1 with h1|h1
  · by_cases ha : a ≤ 9/20
    · refine ⟨(0,2),mem_product.mpr ⟨h0,h2⟩,?_⟩
      norm_num [gap,nodes,widths,budget]
      nlinarith [sq_nonneg (a-9/20)]
    refine ⟨(1,2),mem_product.mpr ⟨h1,h2⟩,?_⟩
    norm_num [gap,nodes,widths,budget]
    nlinarith [sq_nonneg (a-9/20)]
  refine ⟨(0,1),mem_product.mpr ⟨h0,h1⟩,?_⟩
  norm_num [gap,nodes,widths,budget]
  nlinarith [sq_nonneg (a-5/7)]

theorem triple_sharp : Recover three nodes widths 0 0 budget ∧
    Split three nodes widths budget {0,1} {2} ∧
    ∀ p ∈ ({0,1} : Finset ℕ) ×ˢ ({2} : Finset ℕ),
      ∃ a, UnitI a ∧ 0 < gap nodes widths budget p a := by
  refine ⟨(recovery nodes_ok widths_ok).mpr ?_,?_,?_⟩
  · intro d hd
    have he : d = ∅ := card_eq_zero.mp (by omega)
    simpa [he] using triple_covered
  · refine ⟨⟨0,by simp⟩,⟨2,by simp⟩,?_,?_⟩
    · rw [all_active]
      ext i
      simp [three]
    intro i hi j hj
    simp only [mem_singleton,mem_insert] at hi hj
    subst j
    rcases hi with rfl|rfl <;> norm_num [nodes]
  rintro ⟨i,j⟩ hp
  simp only [mem_product,mem_insert,mem_singleton] at hp
  rcases hp with ⟨rfl|rfl,rfl⟩
  · exact ⟨1/2,by norm_num [UnitI,gap,nodes,widths,budget]⟩
  exact ⟨1/3,by norm_num [UnitI,gap,nodes,widths,budget]⟩

end
end Recovery
