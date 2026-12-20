import Cycle

/-! Picking one vertex from each part except a designated missing part
gives a distinct induced path. -/
namespace OddPaths
open Finset
noncomputable section
variable {k : ℕ} {s : Sizes k}

abbrev Pick (s : Sizes k) (a : Slot k) := (i : Others a) → Fin (s i.val)
abbrev Config (s : Sizes k) := Σ a : Slot k, Pick s a

def select {a : Slot k} (p : Pick s a) (i : Others a) : Point s := ⟨i.val,p i⟩
def chosen (c : Config s) := univ.image (select c.snd)

theorem chosen_mem {a : Slot k} (p : Pick s a) (i : Others a) :
    select p i ∈ chosen (s := s) ⟨a,p⟩ := mem_image_of_mem _ (mem_univ _)

theorem chosen_eq {a : Slot k} (p : Pick s a) (q : Pick s a)
    (e : chosen (s := s) ⟨a,p⟩ = chosen (s := s) ⟨a,q⟩) : p = q := by
  funext i
  have x := chosen_mem p i
  rw [e] at x
  obtain ⟨j,_,f⟩ := mem_image.mp x
  have r : j = i := Subtype.ext (congrArg Sigma.fst f)
  subst j
  exact eq_of_heq (Sigma.mk.inj f.symm).2

theorem chosen_inj (s : Sizes k) : Function.Injective (chosen (s := s)) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ e
  by_cases r : a=b
  · subst b
    rw [chosen_eq p q e]
  let i : Others a := ⟨b,Ne.symm r⟩
  have x := chosen_mem p i
  rw [e] at x
  obtain ⟨j,_,f⟩ := mem_image.mp x
  exact (j.property (congrArg Sigma.fst f)).elim

theorem selected (h : 4 ≤ k) (c : Config s) :
    (cycle s h).isPath k (chosen c) := by
  obtain ⟨a,p⟩ := c
  refine ⟨fun i => select p (skip a i),?_,?_,?_⟩
  · exact fun _ _ e => walk_inj a (congrArg Sigma.fst e)
  · ext v
    constructor
    · intro u
      obtain ⟨i,_,rfl⟩ := mem_image.mp u
      obtain ⟨j,rfl⟩ := (skip_bij a).surjective i
      exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    · intro u
      obtain ⟨i,_,rfl⟩ := mem_image.mp u
      exact chosen_mem _ _
  · intro i j
    rw [cycle_adj]
    exact walk_link a i j

theorem pick_count (s : Sizes k) (a : Slot k) :
    Fintype.card (Pick s a) = ∏ i ∈ (univ.erase a), s i := by
  have o (i : Slot k) : i ∈ univ.erase a ↔ i ≠ a := by simp
  rw [prod_subtype (F := inferInstance) _ o]
  simp only [Pick,Fintype.card_pi,Fintype.card_fin]

theorem config_count (s : Sizes k) :
    Fintype.card (Config s) = ∑ a, ∏ i ∈ univ.erase a, s i := by
  simp only [Config,Fintype.card_sigma,pick_count]

end
end OddPaths
