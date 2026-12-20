import Weights

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y z : V} {S : Finset V}

def sectionSum (G : SimpleGraph V) (x : V) (S : Finset V) :=
  ∑ U ∈ S.powersetCard 2, mass G (insert x U)

def charge (G : SimpleGraph V) (x : V) := sectionSum G x (G.neighborFinset x)

theorem price (a : G.Adj x y) (b : G.Adj x z) (c : y ≠ z) :
    mass G {x,y,z} = w (G.degree x) (G.degree y) (G.degree z) := by
  simp [mass,w,a.ne,b.ne,c,add_assoc]

theorem separate (m : y ∉ S) (e : G.neighborFinset x = insert y S) :
    charge G x = sectionSum G x S + ∑ z ∈ S, w (G.degree x) (G.degree y) (G.degree z) := by
  have a : G.Adj x y := (mem_neighborFinset _ _ _).mp (e.symm ▸ mem_insert_self _ _)
  unfold charge sectionSum
  rw [e,powersetCard_succ_insert m 1,sum_union]
  · congr 1
    rw [powersetCard_one,sum_image,sum_map]
    · apply sum_congr rfl
      intro z hz
      have b : G.Adj x z := (mem_neighborFinset _ _ _).mp (e.symm ▸ mem_insert_of_mem hz)
      exact price a b (by rintro rfl; contradiction)
    intro U h W f j
    have u : y ∉ U := fun t => m ((mem_powersetCard.mp (by rw [powersetCard_one]; exact h)).1 t)
    have v : y ∉ W := fun t => m ((mem_powersetCard.mp (by rw [powersetCard_one]; exact f)).1 t)
    simpa only [erase_insert u,erase_insert v] using congrArg (fun s : Finset V => s.erase y) j
  refine disjoint_left.mpr fun U h f => ?_
  obtain ⟨W,_,rfl⟩ := mem_image.mp f
  exact m ((mem_powersetCard.mp h).1 (mem_insert_self _ _))

theorem pairLower (n : S ⊆ G.neighborFinset x) (pos : ∀ z ∈ S, 1 ≤ G.degree z) :
    (S.card.choose 2:ℝ) * w (G.degree x) 1 1 ≤ sectionSum G x S := by
  rw [← card_powersetCard,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro U h
  obtain ⟨s,t⟩ := mem_powersetCard.mp h
  obtain ⟨a,b,c,rfl⟩ := card_eq_two.mp t
  have u := s (mem_insert_self _ _)
  have v := s (mem_insert_of_mem (mem_singleton_self _))
  rw [price ((mem_neighborFinset _ _ _).mp (n u)) ((mem_neighborFinset _ _ _).mp (n v)) c]
  exact monoW le_rfl (pos a u) (pos b v)

theorem pairExact (n : S ⊆ G.neighborFinset x) (pos : ∀ z ∈ S, G.degree z = 1) :
    sectionSum G x S = (S.card.choose 2:ℝ) * w (G.degree x) 1 1 := by
  rw [← card_powersetCard,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro U h
  obtain ⟨s,t⟩ := mem_powersetCard.mp h
  obtain ⟨a,b,c,rfl⟩ := card_eq_two.mp t
  have u := s (mem_insert_self _ _)
  have v := s (mem_insert_of_mem (mem_singleton_self _))
  rw [price ((mem_neighborFinset _ _ _).mp (n u)) ((mem_neighborFinset _ _ _).mp (n v)) c,
     pos _ u,pos _ v]

end
end Spider
