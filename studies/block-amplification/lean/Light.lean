import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

namespace Amplify
open Finset
noncomputable section

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- Each marked coordinate is fixed at the top. All other coordinates range
independently over the original family. -/
def light (F : Finset (Finset V)) (A : Finset D) : Finset (D → Finset V) :=
  Fintype.piFinset fun d => if d ∈ A then {univ} else F

omit [DecidableEq V] in
theorem light_card (F : Finset (Finset V)) (A : Finset D) :
    (light F A).card = F.card ^ (Fintype.card D - A.card) := by
  rw [light, Fintype.card_piFinset]
  have h : univ.filter (fun d => d ∉ A) = Aᶜ := by ext; simp
  simp only [apply_ite Finset.card, card_singleton, prod_ite, prod_const, one_pow, one_mul,
    h, card_compl]

theorem light_join (F : Finset (Finset V))
    (hc : ∀ x ∈ F, ∀ y ∈ F, x ∪ y ∈ F) {A B : Finset D} {x y : D → Finset V}
    (hx : x ∈ light F A) (hy : y ∈ light F B) :
    (fun d => x d ∪ y d) ∈ light F (A ∪ B) := by
  rw [light, Fintype.mem_piFinset] at hx hy ⊢
  intro d
  specialize hx d
  specialize hy d
  by_cases ha : d ∈ A
  · simp [ha] at hx
    simp [ha, hx]
  by_cases hb : d ∈ B
  · simp [hb] at hy
    simp [hb, hy]
  simp only [mem_union, ha, hb, or_self, ite_false] at hx hy ⊢
  exact hc _ hx _ hy

/-- Count a point in an unmarked coordinate without dividing by the family size. -/
theorem light_count (F : Finset (Finset V)) (A : Finset D)
    {d : D} (hd : d ∉ A) (v : V) :
    ((light F A).filter fun x => v ∈ x d).card * F.card =
      (F.filter fun x => v ∈ x).card * (light F A).card := by
  let f : D → Finset (Finset V) := fun i => if i ∈ A then {univ} else F
  let g : D → Finset (Finset V) := fun i => if i = d then F.filter (v ∈ ·) else f i
  have hf : f d = F := ite_eq_right hd
  have hg : g d = F.filter (v ∈ ·) := ite_eq_left rfl
  have he : (light F A).filter (fun x => v ∈ x d) = Fintype.piFinset g := by
    ext x
    change x ∈ (Fintype.piFinset f).filter (fun z => v ∈ z d) ↔ _
    rw [mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hx, hv⟩ i
      by_cases hi : i = d
      · subst i
        rw [hg, mem_filter, ← hf]
        exact ⟨hx d, hv⟩
      rw [show g i = f i from ite_eq_right hi]
      exact hx i
    · intro hx
      have hxd := hx d
      rw [hg, mem_filter] at hxd
      refine ⟨fun i => ?_, hxd.2⟩
      by_cases hi : i = d
      · subst i
        exact hf.symm ▸ hxd.1
      rw [← show g i = f i from ite_eq_right hi]
      exact hx i
  have hp : (∏ i ∈ univ.erase d, (g i).card) = ∏ i ∈ univ.erase d, (f i).card := by
    apply prod_congr rfl
    intro i hi
    rw [show g i = f i from ite_eq_right (mem_erase.mp hi).1]
  rw [he, show light F A = Fintype.piFinset f from rfl,
    Fintype.card_piFinset, Fintype.card_piFinset,
    ← mul_prod_erase univ (fun i => (g i).card) (mem_univ d),
    ← prod_erase_mul univ (fun i => (f i).card) (mem_univ d),
    hg, hf, hp, mul_assoc]

end
end Amplify
