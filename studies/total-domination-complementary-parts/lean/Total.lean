import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find

/-! Finite simple graphs and total domination on arbitrary target sets.
The covering vertices may lie outside the targets. -/
namespace DeltaTotal
open Finset
open scoped Classical
noncomputable section

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loop : ∀ x, ¬adj x x

variable {V : Type}
namespace Graph
def Live (G : Graph V) := ∀ x, ∃ y, G.adj x y
def Covers (G : Graph V) (S D : Finset V) := ∀ x ∈ S, ∃ y ∈ D, G.adj x y
def possible (G : Graph V) (S : Finset V) (n : ℕ) :=
  ∃ D : Finset V, G.Covers S D ∧ #D = n
def cost (G : Graph V) (S : Finset V) :=
  if p : ∃ n, G.possible S n then Nat.find p else 0

def hits (G : Graph V) (S D : Finset V) := S.filter (fun x => ∃ y ∈ D, G.adj x y)

variable {G : Graph V} {S T D E : Finset V} {x y : V}

theorem ne (a : G.adj x y) : x ≠ y := by
  rintro rfl
  exact G.loop _ a

theorem mem_hits : x ∈ G.hits S D ↔ x ∈ S ∧ ∃ y ∈ D, G.adj x y := mem_filter

theorem cost_le (q : G.Covers S D) : G.cost S ≤ #D := by
  have p : ∃ n, G.possible S n := ⟨_,D,q,rfl⟩
  rw [cost,dite_eq_left p]
  exact Nat.find_min' p ⟨D,q,rfl⟩

theorem Live.small (h : G.Live) (S : Finset V) :
    ∃ D : Finset V, G.Covers S D ∧ #D ≤ #S := by
  choose f a using h
  exact ⟨S.image f,fun x hx => ⟨f x,mem_image_of_mem _ hx,a x⟩,card_image_le⟩

theorem Live.bound (h : G.Live) (S : Finset V) : G.cost S ≤ #S := by
  obtain ⟨_,a,b⟩ := h.small S
  exact (cost_le a).trans b

theorem Live.minimizer (h : G.Live) (S : Finset V) :
    ∃ D : Finset V, G.Covers S D ∧ #D = G.cost S := by
  obtain ⟨D,q,_⟩ := h.small S
  have p : ∃ n, G.possible S n := ⟨_,D,q,rfl⟩
  rw [cost,dite_eq_left p]
  exact Nat.find_spec p

theorem Covers.union (q : G.Covers S D) (r : G.Covers T E) : G.Covers (S ∪ T) (D ∪ E) := by
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨y,hy,a⟩ := q x hx
    exact ⟨y,mem_union_left _ hy,a⟩
  · obtain ⟨y,hy,a⟩ := r x hx
    exact ⟨y,mem_union_right _ hy,a⟩

theorem Live.subadd (h : G.Live) (S T : Finset V) :
    G.cost (S ∪ T) ≤ G.cost S + G.cost T := by
  obtain ⟨D,q,e⟩ := h.minimizer S
  obtain ⟨E,r,f⟩ := h.minimizer T
  rw [← e,← f]
  exact (cost_le (q.union r)).trans (card_union_le ..)

theorem Live.extend (h : G.Live) (S D : Finset V) :
    G.cost S + #(G.hits S D) ≤ #S + #D := by
  have t : G.hits S D ⊆ S := filter_subset ..
  have r : G.Covers (G.hits S D) D := fun _ hx => (mem_hits.mp hx).2
  have u := h.subadd (G.hits S D) (S \ G.hits S D)
  rw [union_sdiff_of_subset t] at u
  have b := h.bound (S \ G.hits S D)
  rw [card_sdiff_of_subset t] at b
  have := cost_le r
  have := card_le_card t
  omega

theorem Live.two (h : G.Live) (n : 2 ≤ #S) : 2 ≤ G.cost S ∨ ∃ y, ∀ x ∈ S, G.adj x y := by
  obtain ⟨D,a,b⟩ := h.minimizer S
  by_cases z : 2 ≤ #D
  · exact Or.inl (b ▸ z)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #S by omega)
  obtain ⟨y,hy,_⟩ := a x hx
  refine Or.inr ⟨y,?_⟩
  intro u hu
  obtain ⟨v,hv,e⟩ := a _ hu
  rwa [← card_le_one.mp (by omega : #D ≤ 1) _ hv _ hy]

variable [Fintype V]

def degree (G : Graph V) (x : V) := #(univ.filter (G.adj x))
def k (G : Graph V) := #(univ.image G.degree)
def gamma (G : Graph V) := G.cost univ

def delta (G : Graph V) : Graph V where
  adj x y := x ≠ y ∧ (if G.degree x = G.degree y then ¬ G.adj x y else G.adj x y)
  symm := by
    intro x y a
    refine ⟨a.1.symm,?_⟩
    by_cases e : G.degree x = G.degree y
    · simpa [e,show G.adj y x ↔ G.adj x y from ⟨G.symm,G.symm⟩] using a.2
    · simpa [e,Ne.symm e,show G.adj y x ↔ G.adj x y from ⟨G.symm,G.symm⟩] using a.2
  loop := fun _ a => a.1 rfl

end Graph

def Conjecture4 :=
  ∀ (V : Type) [Fintype V] (G : Graph V), G.Live → G.delta.Live →
    G.gamma + G.delta.gamma ≤ Fintype.card V + 2 * G.k

end
end DeltaTotal
