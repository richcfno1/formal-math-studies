import Core

namespace Lights
namespace Family

open SimpleGraph
open scoped Classical

abbrev V (t : ℕ) := Core.I ⊕ (Fin t × Bool)

variable {t : ℕ}

def holes : V t → Finset (V t)
  | .inl i => (Core.nbr i).map Function.Embedding.inl
  | .inr (j,b) => {.inr (j,!b)}

theorem relation (x y : V t) : y ∈ holes x ↔ x ∈ holes y := by
  rcases x with i|⟨j,b⟩ <;> rcases y with r|⟨s,c⟩ <;> simp [holes,Finset.mem_map]
  · exact (Core.valid i).2 r |>.symm
  · cases b <;> cases c <;> simp [eq_comm]

theorem diagonal (x : V t) : x ∉ holes x := by
  rcases x with i|⟨j,b⟩
  · simpa [holes,Finset.mem_map] using (Core.valid i).1
  · cases b <;> simp [holes]

def missing (t : ℕ) : SimpleGraph (V t) where
  Adj x y := y ∈ holes x
  symm := ⟨fun _ _ => (relation _ _).mp⟩
  loopless := ⟨diagonal⟩

def dense (t : ℕ) := (missing t)ᶜ

theorem order (t : ℕ) : Fintype.card (V t)=12+2*t := by
  simp [V,Core.I,Nat.mul_comm]

theorem neighbors (t : ℕ) (v : V t) : (missing t).neighborFinset v=holes v := by
  ext u
  rw [mem_neighborFinset]
  rfl

theorem missing_edges (t : ℕ) : edges (missing t)=11+t := by
  have a := sum_degree (missing t)
  have d : ∑ x : V t, (holes x).card = 22+t*2 := by
    rw [Fintype.sum_sum_type]
    simp [holes,Core.volume]
  have z : 22+t*2=2*edges (missing t) := by
    rw [← d,← a]
    apply Finset.sum_congr rfl
    intro v _
    rw [← card_neighborFinset_eq_degree]
    exact congrArg Finset.card (neighbors _ _).symm
  omega

theorem size (t : ℕ) : edges (dense t)+(11+t)=(12+2*t).choose 2 := by
  have h := complement_edges (missing t)
  rwa [order,missing_edges] at h

theorem core {l : ℕ} (x : State (V t) l) (i : Core.I) :
    around (missing t) x (.inl i)=∑ j ∈ Core.nbr i,x (.inl j) := by
  unfold around
  rw [neighbors,holes,Finset.sum_map]
  rfl

theorem leaf {l : ℕ} (x : State (V t) l) (j : Fin t) (b : Bool) :
    around (missing t) x (.inr (j,b))=x (.inr (j,!b)) := by
  unfold around
  rw [neighbors,holes,Finset.sum_singleton]

end Family
end Lights
