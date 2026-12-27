import Faults

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

def recover (r e : ℕ) := ∀ U A B : Finset ι, U.card ≤ r → A.card ≤ e → B.card ≤ e →
  ∀ (p q : Signal) (y : ι → Reading), p.natDegree < d → q.natDegree < d →
  (∀ i ∈ S \ (U ∪ A), fits (J i) p (y i)) →
  (∀ i ∈ S \ (U ∪ B), fits (J i) q (y i)) → orbit p q

theorem correction (r e : ℕ) : recover J d S r e ↔ robust J d S (r+2*e) := by
  constructor
  · intro h D _ hd p q hp hq hr
    obtain ⟨U,A,B,hu,ha,hb,_,rfl⟩ := split_loss D hd
    let y : ι → Reading := fun i => if i ∈ B then display p else display q
    apply h U A B hu ha hb p q y hp hq
    · intro i hi
      by_cases he : i ∈ B
      · simpa [y,he] using self_report (J i) p
      simp only [y,he,↓reduceIte,exact_report]
      exact hr i (by simp at hi ⊢; tauto)
    intro i hi
    have he : i ∉ B := fun b => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ b)
    simpa [y,he] using self_report (J i) q
  intro h U A B hu ha hb p q y hp hq h₁ h₂
  let D := S ∩ (U ∪ A ∪ B)
  have hd : D.card ≤ r+2*e := by
    have hl : D.card ≤ (U ∪ A ∪ B).card := Finset.card_le_card Finset.inter_subset_right
    have h₃ := Finset.card_union_le U A
    have h₄ := Finset.card_union_le (U ∪ A) B
    omega
  apply h D Finset.inter_subset_left hd p q hp hq
  intro i hi
  exact shares (h₁ i (by simp [D] at hi ⊢; tauto)) (h₂ i (by simp [D] at hi ⊢; tauto))

end Herald
