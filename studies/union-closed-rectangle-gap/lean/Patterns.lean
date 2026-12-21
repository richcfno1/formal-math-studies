import Tight
import Edges

/-! # The four exceptional rows prescribe balanced column patterns -/

namespace Rectangle
open Finset
open scoped symmDiff
variable {α : Type} [LinearOrder α] {G Q : Finset (Finset α)} {i : α}

/-- Every extra observed trace supplies at least one of the two new rows. -/
theorem paired_distance (hg : Least G) (hl : pairs G i ⊆ Q)
    (hu : Q ⊆ Rectangle.support G {i}) :
    (G ∆ rectangle Q {i}).card ≤ (G.filter fun x => x ∆ {i} ∉ G).card := by
  have hd : ∀ x ∈ Q, Disjoint x {i} := fun _ hx => support_disjoint (hu hx)
  have hp : ∀ x ∈ pairs G i, Disjoint x {i} := fun _ hx => hd _ (hl hx)
  have ht := section_table hg (least_big hg) (singleton_nonempty i) (singleton_support hg i)
  have hb : (Q \ pairs G i).card ≤ ∑ t ∈ Q \ pairs G i, Rectangle.count G {i} t := by
    have hw := sum_le_sum (s := Q \ pairs G i) (f := fun _ => 1)
      (g := Rectangle.count G {i}) (fun t h => (ht.sizes t (hu (mem_sdiff.mp h).1)).1)
    simpa using hw
  have h₁ := card_sdiff_add_card_eq_card hl
  have h₂ := sum_sdiff (f := Rectangle.count G {i}) hl
  rw [unpaired_eq]
  have hd₁ := distance_eq (G := G) hd
  have hd₂ := distance_eq (G := G) hp
  rw [card_singleton, pow_one, loss] at hd₁ hd₂
  norm_num at hd₁ hd₂
  omega

/-- Every admissible even intermediate base is realized by a different
balanced column pattern on the four unpaired rows. -/
theorem forced_pattern (hg : Least G)
    (hf : (G.filter fun x => x ∆ {i} ∉ G).card = 4)
    (hl : pairs G i ⊆ Q) (hu : Q ⊆ Rectangle.support G {i})
    (hn : Q.Nonempty) (hc : UC Q) (hk : Q.card < G.card) (hp : Even Q.card) :
    ∃ j : α, j ≠ i ∧ 2 * (G.filter fun x => j ∈ x).card = G.card ∧
      ∀ x ∈ G, x ∆ {i} ∉ G → (j ∈ x ↔ x \ {i} ∈ Q) := by
  have hd : ∀ x ∈ Q, Disjoint x {i} := fun _ hx => support_disjoint (hu hx)
  have hle := paired_distance hg hl hu
  rw [hf] at hle
  have he : ∅ ∉ Q := notMem_mono hu (notMem_erase _ _)
  obtain ⟨j,hj,_,hbal,ha,hr⟩ := even_base_rigidity hg hd hn he hc hk hp
    (by simpa using hle)
  have hji : j ≠ i := by simpa using hj
  refine ⟨j,hji,hbal,?_⟩
  intro x hx hx'
  constructor
  · intro hm
    by_contra ht
    exact hr x (mem_sdiff.mpr ⟨hx, mt (rectangle_mem hd).mp ht⟩) hm
  · intro ht
    have hxq : x ∆ {i} ∈ rectangle Q {i} := by
      apply (rectangle_mem hd).mpr
      have heq : (x ∆ {i}) \ {i} = x \ {i} := by
        ext z
        simp only [mem_sdiff, mem_symmDiff]
        tauto
      rwa [heq]
    have hm := ha _ (mem_sdiff.mpr ⟨hxq,hx'⟩)
    simpa [Finset.mem_symmDiff,hji] using hm

end Rectangle
