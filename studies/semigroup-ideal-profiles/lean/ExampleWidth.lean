import Cover

namespace IdealWidth
open Finset

theorem vec_inj : Function.Injective vec :=
  Function.LeftInverse.injective quad_vec

theorem enum_eq : cells 4 sample = words.toFinset.image vec := by
  ext x
  rw [cells_iff sample_numerical,sample_iff,mem_image]
  constructor
  · intro hx
    exact ⟨quad x,List.mem_toFinset.mpr ((word_iff _).mpr (by rwa [vec_quad])),vec_quad x⟩
  · rintro ⟨z,hz,rfl⟩
    exact (word_iff _).mp (List.mem_toFinset.mp hz)

theorem sample_size : {I | Normal sample I}.ncard = 167 := by
  rw [all_ideals sample_numerical,enum_eq,card_image_of_injective _ vec_inj,
    List.toFinset_card_of_nodup sizes.2.1,sizes.1]

theorem sample_lower : Attains sample 0 25 := by
  have he : ((cells 4 sample).filter fun x => wt x = 5) = rankFive.toFinset.image vec := by
    ext x
    rw [mem_filter,cells_iff sample_numerical,sample_iff,mem_image]
    constructor
    · intro hx
      exact ⟨quad x,List.mem_toFinset.mpr ((five_iff _).mpr (by rwa [vec_quad])),vec_quad x⟩
    · rintro ⟨z,hz,rfl⟩
      exact (five_iff _).mp (List.mem_toFinset.mp hz)
  have ht := attainable_layer sample_numerical 5
  rwa [he,card_image_of_injective _ vec_inj,List.toFinset_card_of_nodup sizes.2.2.2,
    sizes.2.2.1] at ht

theorem compare_chain {x y : Quad} {L : List Quad} (h : L.Pairwise (· ≤ ·))
    (hx : x ∈ L) (hy : y ∈ L) : x ≤ y ∨ y ≤ x := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl le_rfl
      · exact Or.inl (hh _ hy)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inr (hh _ hx')
      · exact ih ht hx' hy

theorem chains_bound (C : List (List Quad)) (hc : ∀ L ∈ C, L.Pairwise (· ≤ ·))
    (A : Finset Quad) (ha : ∀ x ∈ A, x ∈ C.flatten)
    (hf : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) : A.card ≤ C.length := by
  induction C generalizing A with
  | nil =>
    have hz : A = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by simpa using ha x hx
    rw [hz,card_empty]
    exact Nat.zero_le _
  | cons L C ih =>
    have hL := hc L List.mem_cons_self
    have h₁ : (A.filter (· ∈ L)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx₀,hx₁⟩ := mem_filter.mp hx
      obtain ⟨hy₀,hy₁⟩ := mem_filter.mp hy
      rcases compare_chain hL hx₁ hy₁ with he | he
      · exact hf x hx₀ y hy₀ he
      · exact (hf y hy₀ x hx₀ he).symm
    have h₂ : (A.filter (· ∉ L)).card ≤ C.length := by
      apply ih (fun a h => hc a (List.mem_cons_of_mem _ h))
      · intro x hx
        obtain ⟨h₀,h₁'⟩ := mem_filter.mp hx
        exact (List.mem_append.mp (ha x h₀)).resolve_left h₁'
      · exact fun x hx y hy => hf _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
    have := card_filter_add_card_filter_not (s := A) (fun x => x ∈ L)
    rw [List.length_cons]
    omega

theorem sample_exact : Exact sample 0 25 := by
  refine ⟨sample_lower,?_⟩
  intro A ha
  let name := fun I => quad (coords 4 I)
  have he (I : Set ℕ) : vec (name I) = coords 4 I := vec_quad _
  have hcl (I) (hi : I ∈ A) := closed sample_numerical (ha.1 I hi)
  have hin : Set.InjOn name ↑A := by
    intro I hi J hj hij
    apply coord_inj (hcl _ hi) (hcl _ hj)
    rw [← he I,hij,he]
  rw [← card_image_iff.mpr hin]
  have hs : ∀ z ∈ A.image name, z ∈ chains.flatten := by
    intro z hz
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hz
    have hw : name I ∈ words := by
      rw [word_iff,he,← sample_iff,expand_inverse (hcl I hi)]
      exact ha.1 I hi
    exact List.contains_iff_mem.mp (List.all_eq_true.mp covered (name I) hw)
  refine chains_bound chains ordered _ hs ?_
  intro x hx y hy h
  obtain ⟨I,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨J,hj,rfl⟩ := mem_image.mp hy
  have hu := vec_le h
  rw [he,he] at hu
  have := (ordinary_width.mp ha).2 J hj I hi ((inclusion (hcl _ hj) (hcl _ hi)).mpr hu)
  rw [this]

end IdealWidth
