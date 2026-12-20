import Existence

namespace Randic

open Finset
noncomputable section

variable {E : Graph} {e f : Edge} {x y k m : ℕ}

/-- A pair that cannot be joined in at most two steps. -/
def Far (E : Graph) (x y : ℕ) :=
  ∀ e ∈ E, x ∈ e → ∀ f ∈ E, y ∈ f → ∀ v ∈ e, v ∉ f

theorem Far.swap (h : Far E x y) : Far E y x :=
  fun e a b f c d v p q => h f c d e a b v q p

theorem Far.avoid (h : Far E x y) (a : e ∈ E) (b : x ∈ e) : y ∉ e :=
  fun c => h e a b e a c x b b

def change (x y v : ℕ) := if v = y then x else v

def shift (x y : ℕ) (e : Edge) := e.image (change x y)

def merge (x y : ℕ) (E : Graph) := E.image (shift x y)

theorem collision {u v : ℕ} (g : change x y u = change x y v) :
    u = v ∨ (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
  unfold change at g
  split_ifs at g <;> omega

theorem onEdge (h : Far E x y) (a : e ∈ E) : Set.InjOn (change x y) ↑e := by
  intro u hu v hv g
  rcases collision g with p | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact p
  · exact (h.avoid a hu hv).elim
  · exact (h.avoid a hv hu).elim

theorem impossible (h : Far E x y) (a : e ∈ E) (b : f ∈ E)
    (p : x ∈ e) (q : y ∈ f) (r : 1 < e.card) (g : shift x y e = shift x y f) : False := by
  obtain ⟨v,u,l⟩ := exists_mem_ne r x
  have t : v ≠ y := by rintro rfl; exact h.avoid a p u
  have w : change x y v ∈ shift x y f := g ▸ (mem_image_of_mem (change x y) u : _ ∈ shift x y e)
  obtain ⟨z,hz,d⟩ := mem_image.mp w
  rcases collision d with rfl | j | j
  · exact h e a p f b q _ u hz
  · exact t j.2
  · exact l j.2

theorem onFamily (h : Far E x y) (q : Has k m E) (hk : 2 ≤ k) :
    Set.InjOn (shift x y) ↑E := by
  intro e a f b g
  apply eq_of_subset_of_card_le _ (by rw [q.2 e a,q.2 f b])
  intro u hu
  have w : change x y u ∈ shift x y f := g ▸ (mem_image_of_mem (change x y) hu : _ ∈ shift x y e)
  obtain ⟨v,hv,d⟩ := mem_image.mp w
  rcases collision d with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hv
  · exact (impossible h b a hv hu (by rw [q.2 f b]; omega) g.symm).elim
  · exact (impossible h a b hu hv (by rw [q.2 e a]; omega) g).elim

theorem merged (h : Far E x y) (q : Has k m E) (hk : 2 ≤ k) :
    Has k m (merge x y E) := by
  refine ⟨(card_image_iff.mpr (onFamily h q hk)).trans q.1,?_⟩
  intro e a
  obtain ⟨f,b,rfl⟩ := mem_image.mp a
  exact (card_image_iff.mpr (onEdge h b)).trans (q.2 f b)

end
end Randic
