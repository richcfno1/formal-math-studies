import Project

/-! # What survives the removal of the markers -/

namespace Capped
open Finset

theorem Transitive.equal {I : Type} [DecidableEq I] {F : Family I}
    (h : Transitive F) (i j : I) : frequency F i = frequency F j := by
  have bound (a b : I) : deg F a ≤ deg F b := by
    obtain ⟨e,he,hm⟩ := h a b
    apply card_le_card_of_injOn (fun x => x.image e)
    · intro x hx
      obtain ⟨hF,ha⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hm x hF,mem_image.mpr ⟨a,ha,he⟩⟩
    · intro x _ y _ heq
      exact image_injective e.injective heq
  have hde := le_antisymm (bound i j) (bound j i)
  unfold deg at hde
  rw [frequency,frequency,hde]

namespace Symmetric

variable {J : Type} [Fintype J] [DecidableEq J] (s : ℕ)

theorem proj_sub (j : J) :
    (primary s j).image (project s (reps s)) ⊆ reduced J s (reps s) :=
  image_subset_image (primary_sub s j)

theorem reduced_closed (k : ℕ) : Closed (reduced J s k) := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨a ∪ b,layers_closed s k ha hb,project_union s k a b⟩

theorem proj_degree (h : Fintype.card J = 2*s) (hs : 2 ≤ s)
    (p : Point J s (reps s)) :
    deg (reduced J s (reps s)) p ≤ (s+2)*2^width s := by
  have hsub : ((reduced J s (reps s)).filter fun x => p ∈ x) ⊆
      ((layers J s (reps s)).filter fun x => Sum.inr p.val ∈ x).image
        (project s (reps s)) := by
    intro y hy
    obtain ⟨hy,hp⟩ := mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,(mem_project _ _ _ _).mp hp⟩,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (degree_upper s h hs _))

/-- In a fixed pair of singleton layers the union label is known in advance.
Projection is injective on that output layer. -/
theorem proj_fibers (h : Fintype.card J = 2*s) (hs : 2 ≤ s) (j l : J)
    (hne : j ≠ l) (z : Finset (Point J s (reps s))) :
    ((((primary s j).image (project s (reps s)) ×ˢ
       (primary s l).image (project s (reps s))).filter fun p => p.1 ∪ p.2 = z).card *
      2^retained s) ≤ 2^width s * 2^width s := by
  classical
  let π := project (J := J) s (reps s)
  let D := (((primary s j).image π ×ˢ (primary s l).image π).filter
    fun p => p.1 ∪ p.2 = z)
  have lift (p : Finset (Point J s (reps s)) × Finset (Point J s (reps s)))
      (hp : p ∈ D) :
      ∃ a ∈ primary s j, ∃ b ∈ primary s l, (π a,π b) = p ∧ π (a ∪ b) = z := by
    obtain ⟨hxy,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨a,ha,hax⟩ := mem_image.mp hx
    obtain ⟨b,hb,hby⟩ := mem_image.mp hy
    refine ⟨a,ha,b,hb,Prod.ext hax hby,?_⟩
    exact (project_union _ _ _ _).trans (by change π a ∪ π b = z; rw [hax,hby,he])
  change D.card * _ ≤ _
  rcases D.eq_empty_or_nonempty with hD | ⟨p,hp⟩
  · simp [hD]
  obtain ⟨a,ha,b,hb,_,he⟩ := lift p hp
  let E := ((primary s j ×ˢ primary s l).filter fun q => q.1 ∪ q.2 = a ∪ b)
  have hu : D ⊆ E.image (fun q => (π q.1,π q.2)) := by
    intro q hq
    obtain ⟨x,hx,y,hy,hxy,he'⟩ := lift q hq
    have hh : x ∪ y = a ∪ b :=
      project_inj s (reps s) ({j} ∪ {l}) (union_mem _ _ hx hy)
        (union_mem _ _ ha hb) (he'.trans he.symm)
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hh⟩,hxy⟩
  exact (Nat.mul_le_mul_right _ ((card_le_card hu).trans card_image_le)).trans
    (union_fibers s h hs j l hne _)

end Symmetric
end Capped
