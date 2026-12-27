import Diameter

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

variable (ε : ι → ℝ) (R : ℝ) (r e : ℕ)

def stable := ∀ U A B : Finset ι, U.card ≤ r → A.card ≤ e → B.card ≤ e →
  ∀ (p q : Signal) (y : ι → Reading), p.natDegree < d → q.natDegree < d →
  (∀ i ∈ S \ (U ∪ A), close (J i) p (y i) (ε i)) →
  (∀ i ∈ S \ (U ∪ B), close (J i) q (y i) (ε i)) →
    bounded (p-q) (2*R) ∨ bounded (p+q) (2*R)

theorem stability (he : ∀ i ∈ S, 0 ≤ ε i) : stable J d S ε R r e ↔
    ∀ D ⊆ S, D.card ≤ r+2*e → certificate J d (S \ D) ε R := by
  constructor
  · intro h D _ hd
    rw [← diameter]
    intro p q y hp hq h₁ h₂
    obtain ⟨U,A,B,hu,ha,hb,_,rfl⟩ := split_loss D hd
    let z : ι → Reading := fun i =>
      if i ∈ B then display p else if i ∈ A then display q else y i
    apply h U A B hu ha hb p q z hp hq
    · intro i hi
      obtain ⟨hi,hu⟩ := Finset.mem_sdiff.mp hi
      have hn : i ∉ A := fun e => hu (Finset.mem_union_right _ e)
      by_cases ht : i ∈ B
      · simp only [z,ht,↓reduceIte]
        exact exact_close (he i hi)
      simp only [z,ht,hn,↓reduceIte]
      exact h₁ i (Finset.mem_sdiff.mpr ⟨hi,fun e => (Finset.mem_union.mp e).elim hu ht⟩)
    intro i hi
    obtain ⟨hi,hu⟩ := Finset.mem_sdiff.mp hi
    have hn : i ∉ B := fun e => hu (Finset.mem_union_right _ e)
    by_cases ht : i ∈ A
    · simp only [z,ht,hn,↓reduceIte]
      exact exact_close (he i hi)
    simp only [z,ht,hn,↓reduceIte]
    exact h₂ i (by simp at hu ⊢; tauto)
  intro h U A B hu ha hb p q y hp hq h₁ h₂
  let D := S ∩ (U ∪ A ∪ B)
  have hd : D.card ≤ r+2*e := by
    have hl : D.card ≤ (U ∪ A ∪ B).card := Finset.card_le_card Finset.inter_subset_right
    have h₃ := Finset.card_union_le U A
    have h₄ := Finset.card_union_le (U ∪ A) B
    omega
  apply resolve J d _ ε R (h D Finset.inter_subset_left hd) p q y hp hq
  · exact fun i hi => h₁ i (by simp [D] at hi ⊢; tauto)
  exact fun i hi => h₂ i (by simp [D] at hi ⊢; tauto)

end Herald
