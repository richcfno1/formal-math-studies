import ChoiceSet

/-! The converse uses that two different vertices of a path on at least
four vertices never have identical open neighborhoods. -/
namespace OddPaths
open Finset
noncomputable section
variable {k : ℕ} {s : Sizes k}

theorem distinguish (h : 4 ≤ k) {i j : Fin k} (l : i < j) :
    ∃ x, ¬ (near i x ↔ near j x) := by
  by_cases p : i.val = 0
  · by_cases q : j.val = 2
    · exact ⟨⟨3,by omega⟩,by simp [near,p,q]⟩
    · refine ⟨⟨1,by omega⟩,?_⟩
      simp only [near]
      omega
  · refine ⟨⟨i.val-1,by omega⟩,?_⟩
    simp only [near]
    omega

theorem projection (h : 4 ≤ k) (w : Fin k → Point s)
    (e : ∀ i j, (cycle s h).adj (w i) (w j) ↔ near i j) :
    Function.Injective (fun i => (w i).fst) := by
  intro i j t
  change (w i).fst = (w j).fst at t
  have same (x : Fin k) : near i x ↔ near j x := by
    rw [← e,← e j,cycle_adj,cycle_adj,t]
  rcases lt_trichotomy i j with l|q|g
  · obtain ⟨x,r⟩ := distinguish h l
    exact (r (same x)).elim
  · exact q
  · obtain ⟨x,r⟩ := distinguish h g
    exact (r (same x).symm).elim

theorem omitted {q : Fin k → Slot k} (p : Function.Injective q) :
    ∃ a : Slot k, ∀ i, q i ≠ a := by
  have u : ((univ : Finset (Slot k)) \ univ.image q).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ p,card_univ,card_univ]
    simp [Slot]
  obtain ⟨a,f⟩ := card_pos.mp (show 0 < ((univ : Finset (Slot k)) \ univ.image q).card
    by omega)
  exact ⟨a,fun i e => (mem_sdiff.mp f).2 (mem_image.mpr ⟨i,mem_univ _,e⟩)⟩

theorem extract (h : 4 ≤ k) {S : Finset (Point s)} (x : (cycle s h).isPath k S) :
    ∃ c : Config s, chosen c = S := by
  obtain ⟨w,_,rfl,e⟩ := x
  have p := projection h w e
  obtain ⟨a,z⟩ := omitted p
  let q (i : Fin k) : Others a := ⟨(w i).fst,z i⟩
  have b : Function.Bijective q :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j t => p (congrArg Subtype.val t),by rw [others_size,Fintype.card_fin]⟩
  have all (j : Others a) : ∃ x : Fin (s j.val), (⟨j.val,x⟩ : Point s) ∈ univ.image w := by
    obtain ⟨i,rfl⟩ := b.surjective j
    exact ⟨(w i).snd,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  choose f hf using all
  use ⟨a,f⟩
  apply eq_of_subset_of_card_le
  · intro y l
    obtain ⟨j,_,rfl⟩ := mem_image.mp l
    exact hf j
  · have u : Function.Injective (select (s := s) f) :=
      fun _ _ t => Subtype.ext (congrArg Sigma.fst t)
    have d : (chosen (s := s) ⟨a,f⟩).card = k := by
      rw [chosen,card_image_of_injective _ u,card_univ,others_size]
    rw [d]
    exact card_image_le.trans (by simp)

theorem exact_count (s : Sizes k) (h : 4 ≤ k) :
    (cycle s h).copies k = ∑ a, ∏ i ∈ univ.erase a, s i := by
  have e : (cycle s h).paths k = univ.image (chosen (s := s)) := by
    ext S
    rw [Graph.mem_paths,mem_image]
    constructor
    · intro p
      obtain ⟨c,t⟩ := extract h p
      exact ⟨c,mem_univ _,t⟩
    · rintro ⟨c,_,rfl⟩
      exact selected h c
  rw [Graph.copies,e,card_image_of_injective _ (chosen_inj s),card_univ,config_count]

end
end OddPaths
