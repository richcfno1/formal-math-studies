import Credits

noncomputable section
namespace Relay
open Finset

open scoped Classical
variable {I T : Type} [Fintype I] (P : Pool I T)
variable {E : Finset T} {t : T} {d : I → ℝ}

def offsets (E : Finset T) (d : I → ℝ) (t : T) : Finset ℝ :=
  insert 0 ((univ.filter fun U : Finset I => P.left t ∈ U ∧ P.right t ∉ U).image
    (gap P E d))

def splitAt (E : Finset T) (d : I → ℝ) (t : T) :=
  (offsets P E d t).max' (insert_nonempty _ _)

theorem split_nonneg (t : T) (E : Finset T) (d : I → ℝ) :
    0 ≤ splitAt P E d t := le_max' _ _ (mem_insert_self _ _)

theorem split_le (ht : t ∉ E) (h : Hall P (insert t E) d) : splitAt P E d t ≤ P.cost t := by
  apply max'_le
  intro r hr
  rcases mem_insert.mp hr with rfl|h1
  · exact P.pos t
  obtain ⟨U,hU,rfl⟩ := mem_image.mp h1
  simpa [capacity,(mem_filter.mp hU).2.1] using after P ht h U

theorem complement_split (ht : t ∉ E) (h : Hall P (insert t E) d)
    {V : Finset I} (h1 : P.left t ∉ V) (h2 : P.right t ∈ V) :
    splitAt P E d t ≤ P.cost t-gap P E d V := by
  apply max'_le
  intro r hr
  rcases mem_insert.mp hr with rfl|h3
  · apply sub_nonneg.mpr
    simpa [capacity,h2] using after P ht h V
  obtain ⟨U,hU,rfl⟩ := mem_image.mp h3
  obtain ⟨hu1,hu2⟩ := (mem_filter.mp hU).2
  have hu := after P ht h (U ∪ V)
  have hi := after P ht h (U ∩ V)
  simp only [capacity,mem_union,hu1,true_or,↓reduceIte] at hu
  simp [capacity,h1,hu2] at hi
  linarith [supermodular P E d U V]

theorem residual_hall (ht : t ∉ E) (h : Hall P (insert t E) d) :
    Hall P E (fun i => d i-credit P t (splitAt P E d t) i) := by
  intro U
  rw [need,sum_sub_distrib,credit_sum]
  have e := after P ht h U
  change need d U - _ ≤ _
  by_cases hl : P.left t ∈ U <;> by_cases hr : P.right t ∈ U
  · simp [hl,hr]
    simp [gap,capacity,hl,hr] at e
    linarith
  · have lo : gap P E d U ≤ splitAt P E d t :=
      le_max' _ _ (mem_insert_of_mem (mem_image.mpr
        ⟨U,mem_filter.mpr ⟨mem_univ _,hl,hr⟩,rfl⟩))
    simp [hl,hr]
    unfold gap at lo
    linarith
  · have hi := complement_split P ht h hl hr
    simp [hl,hr]
    unfold gap at hi
    linarith
  · simpa [gap,capacity,hl,hr] using e

theorem distribution (E : Finset T) (d : I → ℝ) :
    (∃ x, Covers P E d x) ↔ Hall P E d := by
  constructor
  · rintro ⟨x,hx⟩
    exact necessary P hx
  induction E using Finset.induction_on generalizing d with
  | empty =>
    intro h
    refine ⟨fun _ => 0,?_,?_⟩
    · simp
    · intro i
      simpa [need,supply] using h {i}
  | @insert t E ht ih =>
    intro h
    obtain ⟨x,hx,hd⟩ := ih _ (residual_hall P ht h)
    let y (u : T) := if u = t then splitAt P E d t else x u
    have he : y t = splitAt P E d t := by simp [y]
    have hy (u : T) (hu : u ∈ E) : y u = x u := by
      simp [y,show u ≠ t from ne_of_mem_of_not_mem hu ht]
    refine ⟨y,?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · rw [he]
        exact ⟨split_nonneg P _ _ _,split_le P ht h⟩
      rw [hy u hu]
      exact hx u hu
    · intro i
      have eq : (∑ u ∈ E, credit P u (y u) i) = ∑ u ∈ E, credit P u (x u) i :=
        sum_congr rfl fun u hu => by rw [hy u hu]
      rw [sum_insert ht,he,eq]
      exact sub_le_iff_le_add'.mp (hd i)

end Relay
