import Upgrade

/-! For budgets one and two, no interval assumption is needed for local optimality. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

def Minimal (W : J → Finset ℕ) (b : ℕ) (H : Finset ℕ) : Prop :=
  Robust W H b ∧ ∀ t ∈ H, ¬Robust W (H.erase t) b

-- The arbitrary-subset version is useful for submodularity.
theorem all_test : Robust W H b ↔ ∀ I, Demand I H (inside W I).card b := by
  constructor
  · intro h I
    have sub : slots W (inside W I) ⊆ I := by
      intro t ht
      obtain ⟨j,hj,a⟩ := mem_biUnion.mp ht
      exact (mem_filter.mp hj).2 a
    rcases cut_test.mp h (inside W I) with s|s
    · exact Or.inl (s.trans (card_le_card sub))
    exact Or.inr (s.trans (card_le_card (inter_subset_inter sub Subset.rfl)))
  intro h
  refine cut_test.mpr fun S => ?_
  have sub : S ⊆ inside W (slots W S) := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,fun _ ht => mem_biUnion.mpr ⟨j,hj,ht⟩⟩
  rcases h (slots W S) with s|s
  · exact Or.inl ((Nat.add_le_add_right (card_le_card sub) b).trans s)
  exact Or.inr ((card_le_card sub).trans s)

theorem inside_union (W : J → Finset ℕ) (I L : Finset ℕ) :
    (inside W I).card + (inside W L).card ≤
      (inside W (I ∪ L)).card + (inside W (I ∩ L)).card := by
  classical
  have h : inside W I ∪ inside W L ⊆ inside W (I ∪ L) := by
    intro j hj
    simp only [inside,mem_union,mem_filter,mem_univ,true_and] at *
    exact hj.elim (fun a => a.trans subset_union_left) (fun a => a.trans subset_union_right)
  have e : inside W I ∩ inside W L = inside W (I ∩ L) := by
    ext j
    simp [inside,subset_inter_iff]
  rw [← card_union_add_card_inter,e]
  exact Nat.add_le_add_right (card_le_card h) _

variable {Z I L : Finset ℕ}

theorem missing (h : Robust W H b) (hb : 1 ≤ b) {t : ℕ} (ti : t ∈ I) (th : t ∉ H) :
    (inside W I).card + 1 ≤ I.card := by
  rcases all_test.mp h I with e|e
  · omega
  have sub := card_le_card (show I ∩ H ⊆ I.erase t by
    intro v hv
    obtain ⟨a,c⟩ := mem_inter.mp hv
    exact mem_erase.mpr ⟨fun eq => th (eq ▸ c),a⟩)
  have eq := card_erase_add_one ti
  omega

theorem witness_slot (h : Minimal W b H) (z : Robust W Z b) (small : b ≤ 2)
    {t : ℕ} (ht : t ∈ H \ Z) :
    ∃ I u, t ∈ I ∧ u ∈ I ∧ u ∈ Z \ H ∧
      I.card = (inside W I).card + 1 ∧ b = 2 := by
  obtain ⟨th,tz⟩ := mem_sdiff.mp ht
  have refused := h.2 t th
  rw [all_test] at refused
  push Not at refused
  obtain ⟨I,e⟩ := refused
  have short : I.card < (inside W I).card + b := lt_of_not_ge fun a => e (Or.inl a)
  have low := ((all_test.mp h.1 I).resolve_left short.not_ge)
  have high := ((all_test.mp z I).resolve_left short.not_ge)
  have bad : (I ∩ H.erase t).card < (inside W I).card := lt_of_not_ge fun a => e (Or.inr a)
  have ti : t ∈ I := by
    by_contra ne
    refine bad.not_ge (low.trans (card_le_card ?_))
    intro k hk
    obtain ⟨a,c⟩ := mem_inter.mp hk
    exact mem_inter.mpr ⟨a,mem_erase.mpr ⟨fun eq => ne (eq ▸ a),c⟩⟩
  have diff : ¬ (I ∩ Z) ⊆ I ∩ H.erase t := fun sub => bad.not_ge (high.trans (card_le_card sub))
  obtain ⟨u,a,c⟩ := not_subset.mp diff
  obtain ⟨ui,uz⟩ := mem_inter.mp a
  have uh : u ∉ H := fun hu => c (mem_inter.mpr ⟨ui,mem_erase.mpr ⟨fun eq => tz (eq ▸ uz),hu⟩⟩)
  have pos : 1 ≤ b := by
    have sub := card_le_card (inter_subset_left (s₁ := I) (s₂ := H))
    omega
  have gap := missing z pos ti tz
  exact ⟨I,u,ti,ui,mem_sdiff.mpr ⟨uz,uh⟩,by omega,by omega⟩

theorem collision (h : Robust W H 2) (z : Robust W Z 2)
    {t r u : ℕ} (ti : t ∈ I) (rl : r ∈ L)
    (tz : t ∉ Z) (rz : r ∉ Z) (ui : u ∈ I) (ul : u ∈ L) (uh : u ∉ H)
    (ci : I.card = (inside W I).card + 1) (cl : L.card = (inside W L).card + 1) :
    t = r := by
  classical
  have gap := missing h (by decide) (mem_inter.mpr ⟨ui,ul⟩) uh
  have sum := inside_union W I L
  have cards := card_union_add_card_inter I L
  have critical : (I ∪ L).card < (inside W (I ∪ L)).card + 2 := by omega
  have min := (all_test.mp z (I ∪ L)).resolve_left critical.not_ge
  by_contra ne
  have sub : (I ∪ L) ∩ Z ⊆ ((I ∪ L).erase t).erase r := by
    intro v hv
    obtain ⟨a,c⟩ := mem_inter.mp hv
    exact mem_erase.mpr ⟨fun eq => rz (eq ▸ c),
      mem_erase.mpr ⟨fun eq => tz (eq ▸ c),a⟩⟩
  have bound := card_le_card sub
  have e₁ := card_erase_add_one (show t ∈ I ∪ L from mem_union_left _ ti)
  have e₂ := card_erase_add_one (show r ∈ (I ∪ L).erase t from
    mem_erase.mpr ⟨Ne.symm ne,mem_union_right _ rl⟩)
  omega

theorem local_small (h : Minimal W b H) (small : b ≤ 2) : Opt W b H := by
  classical
  refine ⟨h.1,fun Z z => ?_⟩
  let A := ↥(H \ Z)
  choose I u ht hu uz card eq using fun t : A => witness_slot h z small t.property
  have inj : Function.Injective u := by
    intro t r e
    have h2 := eq t
    have hz : Robust W H 2 := h2 ▸ h.1
    have zz : Robust W Z 2 := h2 ▸ z
    apply Subtype.ext
    exact collision hz zz (ht t) (ht r) (mem_sdiff.mp t.property).2
      (mem_sdiff.mp r.property).2 (hu t) (e ▸ hu r) (mem_sdiff.mp (uz t)).2 (card t) (card r)
  have sub : univ.image u ⊆ Z \ H := by
    intro v hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hv
    exact uz t
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ] at le
  have left : Fintype.card A = (H \ Z).card := Fintype.card_coe _
  have a := card_sdiff_add_card_inter H Z
  have c := card_sdiff_add_card_inter Z H
  rw [inter_comm Z H] at c
  omega

end Outage
