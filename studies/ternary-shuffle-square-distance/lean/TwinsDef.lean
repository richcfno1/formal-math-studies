import Runs
namespace Twins
open Finset
variable {n m r M : ℕ} {X : Input r M}

abbrev Word (n : ℕ) := Fin n → Fin 3

/-- Two equal, disjoint, scattered subsequences in the original word. -/
def Copies (w : Word n) (m : ℕ) :=
  ∃ f g : Fin m → Fin n, StrictMono f ∧ StrictMono g ∧
    (∀ i j, f i ≠ g j) ∧ ∀ i, w (f i) = w (g i)

theorem tidy {w : Word n} (h : Copies w m) :
    ∃ f g : Fin m → Fin n, StrictMono f ∧ StrictMono g ∧ (∀ i j, f i ≠ g j) ∧
      (∀ i, w (f i)=w (g i)) ∧ ∀ i, f i ≤ g i := by
  obtain ⟨f,g,a,b,d,e⟩ := h
  refine ⟨fun i => min (f i) (g i),fun i => max (f i) (g i),
    fun _ _ ij => min_lt_min (a ij) (b ij),fun _ _ ij => max_lt_max (a ij) (b ij),?_,?_,?_⟩
  · intro i j v
    dsimp only at v
    rcases le_total (f i) (g i) with p|p <;>
      rcases le_total (f j) (g j) with q|q
    · rw [min_eq_left p,max_eq_right q] at v
      exact d i j v
    · rw [min_eq_left p,max_eq_left q] at v
      have t := a.injective v
      subst j
      exact d i i (le_antisymm p q)
    · rw [min_eq_right p,max_eq_right q] at v
      have t := b.injective v
      subst j
      exact d i i (le_antisymm q p)
    · rw [min_eq_right p,max_eq_left q] at v
      exact d j i v.symm
  · intro i
    dsimp only
    rcases le_total (f i) (g i) with p|p
    · rw [min_eq_left p,max_eq_right p,e]
    · rw [min_eq_right p,max_eq_left p,e]
  · intro i
    exact (min_le_left _ _).trans (le_max_left _ _)

def leftOut (f g : Fin m → Fin n) :=
  univ \ (univ.image f ∪ univ.image g)

theorem split_counts {f g : Fin m → Fin n} (a : StrictMono f) (b : StrictMono g)
    (d : ∀ i j, f i ≠ g j) (index : Fin n → ℕ) :
    (leftOut f g).card = n-2*m ∧
      ∀ i, (fibre (index ∘ f) i).card + (fibre (index ∘ g) i).card +
        ((leftOut f g).filter (fun z => index z=i)).card = (fibre index i).card := by
  have D : Disjoint (univ.image f) (univ.image g) := by
    rw [disjoint_left]
    intro x A B
    obtain ⟨i,_,rfl⟩ := mem_image.mp A
    obtain ⟨j,_,e⟩ := mem_image.mp B
    exact d i j e.symm
  constructor
  · rw [leftOut,card_sdiff_of_subset (subset_univ _),card_union_of_disjoint D,
      card_image_of_injective _ a.injective,card_image_of_injective _ b.injective,
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  intro i
  let S := univ.image f ∪ univ.image g
  have s : S ∪ leftOut f g = univ := union_sdiff_of_subset (subset_univ _)
  have H : Disjoint S (leftOut f g) := disjoint_sdiff
  have l := congrArg (fun t : Finset (Fin n) => (t.filter (fun x => index x=i)).card) s
  rw [filter_union,card_union_of_disjoint (disjoint_filter_filter H)] at l
  unfold S at l
  rw [filter_union,card_union_of_disjoint (disjoint_filter_filter D),filter_image,
    filter_image,card_image_of_injective _ a.injective,card_image_of_injective _ b.injective] at l
  exact l

def Runs.word (v : Runs X n) (u : ℕ → Bool) : Word n := fun j => color u (v.index j)

end Twins
