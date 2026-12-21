import Project

/-!
# Symmetry of the projected family

A label permutation moves a marked subset to any other marked subset
of the same size. An independent permutation moves the copy index.
Both permutations act on the original layers and commute with projection.
-/

namespace Capped.Symmetric
open Finset

variable {J : Type} [DecidableEq J] {s k : ℕ}

/-- Relabel a subset while prescribing the image of one member. -/
theorem pointed_perm [Fintype J] {U V : Finset J} {i j : J}
    (h : U.card = V.card) (hi : i ∈ U) (hj : j ∈ V) :
    ∃ e : Equiv.Perm J, e i = j ∧ U.image e = V := by
  have hc : Fintype.card {x : J // x ∈ U} = Fintype.card {x : J // x ∈ V} := by
    simpa only [Fintype.card_coe] using h
  have hn : Fintype.card {x : J // x ∉ U} = Fintype.card {x : J // x ∉ V} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc]
  let f := Fintype.equivOfCardEq hc
  let g := f.trans (Equiv.swap (f ⟨i,hi⟩) ⟨j,hj⟩)
  let e := Equiv.subtypeCongr g (Fintype.equivOfCardEq hn)
  have he (x : J) (hx : x ∈ U) : e x = (g ⟨x,hx⟩).val := by
    simp only [e,Equiv.subtypeCongr,Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_pos hx,Equiv.sumCongr_apply,
      Sum.map_inl,Equiv.sumCompl_apply_inl]
  refine ⟨e, ?_, ?_⟩
  · rw [he i hi]
    simp [g]
  · apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [he x hx]
      exact (g ⟨x,hx⟩).property
    · rw [card_image_of_injective _ e.injective,h]

def liftData (e : Equiv.Perm J) (d : Equiv.Perm (Fin k)) :
    Equiv.Perm ((J × Finset J) × Fin k) :=
  (e.prodCongr e.finsetCongr).prodCongr d

def liftGround (e : Equiv.Perm J) (d : Equiv.Perm (Fin k)) :
    Equiv.Perm (Ground J k) :=
  e.sumCongr (liftData e d)

theorem liftData_apply (e : Equiv.Perm J) (d : Equiv.Perm (Fin k))
    (i : J) (U : Finset J) (r : Fin k) :
    liftData e d ((i,U),r) = ((e i,U.image e),d r) := by
  change ((e i,e.finsetCongr U),d r) = _
  rw [Equiv.finsetCongr_apply,map_eq_image]
  rfl

def liftPoint (s : ℕ) (e : Equiv.Perm J) (d : Equiv.Perm (Fin k)) :
    Equiv.Perm (Point J s k) :=
  (liftData e d).subtypeEquiv (by
    rintro ⟨⟨i,U⟩,r⟩
    rw [liftData_apply]
    simp [card_image_of_injective _ e.injective])

variable [Fintype J]

theorem lift_forced (e : Equiv.Perm J) (d : Equiv.Perm (Fin k))
    (T : Finset J) (p : Ground J k) :
    liftGround e d p ∈ forced s k (T.image e) ↔ p ∈ forced s k T := by
  rcases p with i | ⟨⟨i,U⟩,r⟩
  · change Sum.inl (e i) ∈ forced s k (T.image e) ↔ _
    simp
  · change Sum.inr (liftData e d ((i,U),r)) ∈ forced s k (T.image e) ↔ _
    rw [liftData_apply,data_forced,data_forced,card_image_of_injective _ e.injective,
      image_subset_image_iff e.injective]

theorem lift_bits (e : Equiv.Perm J) (d : Equiv.Perm (Fin k))
    (T : Finset J) (p : Ground J k) :
    liftGround e d p ∈ bits s k (T.image e) ↔ p ∈ bits s k T := by
  rcases p with i | ⟨⟨i,U⟩,r⟩
  · change Sum.inl (e i) ∈ bits s k (T.image e) ↔ _
    simp
  · change Sum.inr (liftData e d ((i,U),r)) ∈ bits s k (T.image e) ↔ _
    rw [liftData_apply,data_bits,data_bits,card_image_of_injective _ e.injective,
      image_subset_image_iff e.injective]
    simp

theorem layer_image (e : Equiv.Perm J) (d : Equiv.Perm (Fin k))
    {T : Finset J} {x : Finset (Ground J k)} (hx : x ∈ layer s k T) :
    x.image (liftGround e d) ∈ layer s k (T.image e) := by
  obtain ⟨hl,hu⟩ := (mem_layer _ _).mp hx
  apply (mem_layer _ _).mpr
  constructor
  · intro p hp
    obtain ⟨q,rfl⟩ := (liftGround e d).surjective p
    exact mem_image_of_mem _ (hl ((lift_forced e d T q).mp hp))
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rw [mem_union,lift_forced,lift_bits]
    exact mem_union.mp (hu hq)

theorem project_image (s : ℕ) (e : Equiv.Perm J) (d : Equiv.Perm (Fin k))
    (x : Finset (Ground J k)) :
    project s k (x.image (liftGround e d)) = (project s k x).image (liftPoint s e d) := by
  ext p
  obtain ⟨q,rfl⟩ := (liftPoint s e d).surjective p
  rw [mem_project]
  change liftGround e d (Sum.inr q.val) ∈ x.image (liftGround e d) ↔ _
  simp

theorem reduced_image (e : Equiv.Perm J) (d : Equiv.Perm (Fin k))
    {x : Finset (Point J s k)} (hx : x ∈ reduced J s k) :
    x.image (liftPoint s e d) ∈ reduced J s k := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨T,hT,hy⟩ := mem_biUnion.mp hy
  have hne := (mem_filter.mp hT).2
  exact mem_image.mpr ⟨_,layer_sub s k (hne.image e) (layer_image e d hy),project_image s e d y⟩

theorem transitive (J : Type) [Fintype J] [DecidableEq J] (s k : ℕ) :
    Transitive (reduced J s k) := by
  rintro ⟨⟨⟨i,U⟩,r⟩,hu,hi⟩ ⟨⟨⟨j,V⟩,t⟩,hv,hj⟩
  obtain ⟨e,he,hU⟩ := pointed_perm (hu.trans hv.symm) hi hj
  refine ⟨liftPoint s e (Equiv.swap r t), ?_, fun _ hx => reduced_image _ _ hx⟩
  apply Subtype.ext
  change liftData e (Equiv.swap r t) ((i,U),r) = ((j,V),t)
  rw [liftData_apply,he,hU,Equiv.swap_apply_left]

end Capped.Symmetric
