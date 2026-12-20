import Local

namespace Scatter
namespace Wheels

open Finset
open scoped Classical

variable {b m : ℕ}

def strip (b m : ℕ) (z : Pos) : Finset (Vertex b m) :=
  univ.image (fun i : Fin m => site i z)

theorem strip_mem {i : Fin m} {x z : Pos} :
    (site i x : Vertex b m) ∈ strip b m z ↔ x=z := by
  simp [strip,site,eq_comm]

theorem strip_size (b m : ℕ) (z : Pos) : (strip b m z).card=m := by
  have h : Function.Injective (fun i : Fin m => (site i z : Vertex b m)) := by
    intro a c
    simp [site]
  rw [strip,card_image_of_injective _ h,card_univ,Fintype.card_fin]

theorem strip_rep {S : Finset (Vertex b m)} (a : S.Nonempty) {z : Pos}
    (surv : strip b m z ⊆ (fan b m).survive S) :
    m ≤ (fan b m).cc ((fan b m).survive S) := by
  have h : (fan b m).Pack ((fan b m).survive S) (strip b m z) := by
    refine ⟨surv,?_⟩
    intro x y hx hy path
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have e : i=j := branch a i path
    rw [e]
  exact (strip_size _ _ _).symm.trans_le h.le

def plan (b m : ℕ) := strip b m 0 ∪ strip b m 2

theorem plan_non (b : ℕ) (hm : 0 < m) : (plan b m).Nonempty :=
  ⟨site ⟨0,hm⟩ 0,mem_union_left _ (strip_mem.mpr rfl)⟩

theorem plan_left (b : ℕ) (hm : 0 < m) : (fan b m).survive (plan b m) = strip b m 4 := by
  ext v
  rcases v with j|⟨i,x⟩
  · exact iff_of_false (hub_destroyed (plan_non b hm) j) (by simp [strip,site])
  change site i x ∈ _ ↔ site i x ∈ _
  rw [strip_mem,Graph.survives,← target]
  constructor
  · intro e
    exact ⟨fun h => e (site i 0) (mem_union_left _ (strip_mem.mpr rfl)) ⟨rfl,h⟩,
      fun h => e (site i 2) (mem_union_right _ (strip_mem.mpr rfl)) ⟨rfl,h⟩⟩
  · intro e y t n
    rcases mem_union.mp t with z|z
    · obtain ⟨j,_,rfl⟩ := mem_image.mp z
      exact e.1 ((same _ _ _ _).mp n).2
    · obtain ⟨j,_,rfl⟩ := mem_image.mp z
      exact e.2 ((same _ _ _ _).mp n).2

theorem plan_legal (b : ℕ) (hm : 0 < m) :
    (fan b m).Admissible ((fan b m).survive (plan b m)) := by
  have e := plan_left b hm
  constructor
  · rw [e]
    exact ⟨site ⟨0,hm⟩ 4,strip_mem.mpr rfl⟩
  · intro x y path
    obtain ⟨hx,hy⟩ := path.ends
    rw [e] at hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have r : i=j := branch (plan_non _ hm) i path
    rw [r]
    exact (fan b m).refl _

theorem nis (b : ℕ) (hm : 0 < m) : (fan b m).NIS (-(m:ℤ)) := by
  have a := plan_legal b hm
  have lo := strip_rep (plan_non b hm) (z:=4) (plan_left b hm).symm.subset
  have hi := card_union_le (strip b m 0) (strip b m 2)
  rw [strip_size,strip_size] at hi
  change (plan b m).card ≤ m+m at hi
  refine ⟨⟨_,a,le_antisymm (score_cap hm a) ?_⟩,fun _ h => score_cap hm h⟩
  unfold Graph.score
  omega

end Wheels
end Scatter
