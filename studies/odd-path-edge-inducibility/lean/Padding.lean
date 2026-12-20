import Alternating

/-! Monotonicity of the maximum under padding by a disjoint matching. -/
namespace OddPaths
open Finset
noncomputable section
variable {k m r t : ℕ}

namespace Graph
variable {V W : Type} [DecidableEq V] [DecidableEq W]

def leftLift (G : Graph V) : Finset ((V ⊕ W) × (V ⊕ W)) :=
  G.edges.image (fun e => (Sum.inl e.1,Sum.inl e.2))

def rightLift (H : Graph W) : Finset ((V ⊕ W) × (V ⊕ W)) :=
  H.edges.image (fun e => (Sum.inr e.1,Sum.inr e.2))

def join (G : Graph V) (H : Graph W) : Graph (V ⊕ W) where
  edges := leftLift G ∪ rightLift H
  unique := by
    intro x y a b
    simp only [leftLift,rightLift,mem_union,mem_image,Prod.mk.injEq] at a b
    rcases a with ⟨⟨i,j⟩,z,rfl,rfl⟩ | ⟨⟨i,j⟩,z,rfl,rfl⟩
    · simp at b
      exact G.unique i j z b
    · simp at b
      exact H.unique i j z b

theorem join_size (G : Graph V) (H : Graph W) : (G.join H).size = G.size+H.size := by
  have n : Disjoint (leftLift (W := W) G) (rightLift (V := V) H) := by
    apply disjoint_left.mpr
    intro e a b
    obtain ⟨_,_,rfl⟩ := mem_image.mp a
    obtain ⟨_,_,r⟩ := mem_image.mp b
    simp at r
  rw [size,join,card_union_of_disjoint n,leftLift,rightLift,card_image_of_injective,
    card_image_of_injective]
  · rfl
  all_goals rintro ⟨x,y⟩ ⟨u,v⟩; simp

theorem join_left (G : Graph V) (H : Graph W) (x y : V) :
    (G.join H).adj (.inl x) (.inl y) ↔ G.adj x y := by
  simp [adj,join,leftLift,rightLift]

variable [Fintype V] [Fintype W]
theorem join_copies (G : Graph V) (H : Graph W) (k : ℕ) :
    G.copies k ≤ (G.join H).copies k := by
  apply card_le_card_of_injOn (image (Sum.inl : V → V ⊕ W)) _ (image_injective Sum.inl_injective).injOn
  intro S t
  obtain ⟨w,i,rfl,p⟩ := (G.mem_paths S).mp t
  apply ((G.join H).mem_paths _).mpr
  refine ⟨Sum.inl ∘ w,Sum.inl_injective.comp i,image_image,?_⟩
  exact fun a b => (G.join_left H _ _).trans (p a b)

end Graph

theorem monotone (h : 2 ≤ k) {n : ℕ} (b : m ≤ n) : rho k m ≤ rho k n := by
  obtain ⟨V,i,d,G,e,z⟩ := attained h m
  rw [← z]
  exact (G.join_copies (Graph.matching (n-m)) k).trans
    (below _ h (by rw [Graph.join_size,e,Graph.matching_size];omega))

theorem lower (h : 4 ≤ k) (e : k+1=2*r) (p : 0<t) :
    r*(t+1)*t^(r-1) ≤ rho k ((k+1)*t) := by
  rw [← construction_count h e p]
  exact below _ (by omega) (construction_size h e _)

theorem all_sizes (h : 4 ≤ k) (e : k+1=2*r) (m : ℕ) :
    r*(m/(k+1)+1)*(m/(k+1))^(r-1) ≤ rho k m := by
  by_cases z : m/(k+1) = 0
  · have d : r-1 ≠ 0 := by omega
    simp [z,zero_pow d]
  exact (lower h e (Nat.pos_of_ne_zero z)).trans (monotone (by omega) (Nat.mul_div_le m (k+1)))

end
end OddPaths
