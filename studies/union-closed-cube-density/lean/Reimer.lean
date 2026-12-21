import Cube
import RootDefs

/-! # Raising a union-closed family and packing the intervals below its image -/

namespace Trigger
open Finset
variable {α : Type} [LinearOrder α] {V : Finset α} {F : Finset (Finset α)}

/-- Raise a row in direction i exactly when the upper row is absent. -/
def liftRow (R : Finset (Finset α)) (i : α) (s : Finset α) : Finset α :=
  if insert i s ∈ R then s else insert i s

theorem liftRow_bounds (R : Finset (Finset α)) (i : α) (s : Finset α) :
    s ⊆ liftRow R i s ∧ liftRow R i s ⊆ insert i s := by
  unfold liftRow
  split
  · exact ⟨Subset.rfl,subset_insert _ _⟩
  · exact ⟨subset_insert _ _,Subset.rfl⟩

theorem liftRow_top {R : Finset (Finset α)} (i : α) {s : Finset α} (hs : s ∈ R) :
    insert i s ∈ R.image (liftRow R i) := by
  by_cases ht : insert i s ∈ R
  · exact mem_image.mpr ⟨_,ht,by simp [liftRow]⟩
  · exact mem_image.mpr ⟨_,hs,by simp [liftRow,ht]⟩

/-- Union with a fixed row still preserves the family after a raising step. -/
theorem liftRow_union {R : Finset (Finset α)} (i : α) {a : Finset α}
    (h : ∀ s ∈ R, s ∪ a ∈ R) (t : Finset α) (ht : t ∈ R.image (liftRow R i)) :
    t ∪ a ∈ R.image (liftRow R i) := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  by_cases hi : insert i s ∈ R
  · have hi' := h _ hi
    rw [insert_union] at hi'
    exact mem_image.mpr ⟨_,h s hs,by simp [liftRow,hi,hi']⟩
  · rw [liftRow,ite_eq_right hi,insert_union]
    exact liftRow_top i (h s hs)

/-- No original row can first become a subset of a moving row during a step. -/
theorem liftRow_reflect {R : Finset (Finset α)} (i : α) {a s : Finset α}
    (h : s ∪ a ∈ R) (ha : a ⊆ liftRow R i s) : a ⊆ s := by
  by_cases hi : insert i s ∈ R
  · rwa [liftRow,ite_eq_left hi] at ha
  rw [liftRow,ite_eq_right hi] at ha
  have hn : i ∉ a := by
    intro hx
    have he : s ∪ a = insert i s := Subset.antisymm
      (union_subset (subset_insert _ _) ha)
      (insert_subset (mem_union_right _ hx) subset_union_left)
    exact hi (he ▸ h)
  intro k hk
  exact (mem_insert.mp (ha hk)).resolve_left (fun e => hn (e ▸ hk))

/-- The image stays stable under union with every original row and is
upward closed along the directions processed so far. -/
theorem raising_map (hf : F ⊆ V.powerset) (hu : UC F) (S : Finset α) (hs : S ⊆ V) :
    ∃ f : Finset α → Finset α,
      (∀ x ∈ F, x ⊆ f x ∧ f x ⊆ V) ∧
      (∀ x ∈ F, ∀ a ∈ F, a ⊆ f x → a ⊆ x) ∧
      (∀ a ∈ F, ∀ y ∈ F.image f, y ∪ a ∈ F.image f) ∧
      (∀ j ∈ S, ∀ y ∈ F.image f, insert j y ∈ F.image f) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨id,fun x hx => ⟨Subset.rfl,mem_powerset.mp (hf hx)⟩,
      fun _ _ _ _ h => h,?_,fun j hj => (notMem_empty j hj).elim⟩
    rw [image_id]
    exact fun a ha y hy => hu y hy a ha
  | @insert i S _ ih =>
    have hi := hs (mem_insert_self _ _)
    obtain ⟨f,hb,hr,hst,ht⟩ := ih ((subset_insert i S).trans hs)
    let R := F.image f
    refine ⟨liftRow R i ∘ f,?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨h₁,h₂⟩ := liftRow_bounds R i (f x)
      exact ⟨(hb _ hx).1.trans h₁,h₂.trans (insert_subset hi (hb _ hx).2)⟩
    · intro x hx a ha hax
      exact hr x hx a ha (liftRow_reflect i (hst a ha _ (mem_image_of_mem f hx)) hax)
    · rw [← image_image]
      exact fun a ha => liftRow_union i (hst a ha)
    · rw [← image_image]
      intro j hj y hy
      rcases mem_insert.mp hj with rfl|hj
      · obtain ⟨s,hs',rfl⟩ := mem_image.mp hy
        have he : insert j (liftRow R j s) = insert j s := by
          unfold liftRow
          split <;> simp
        rw [he]
        exact liftRow_top j hs'
      · have h : ∀ z ∈ R, z ∪ {j} ∈ R := by
          intro z hz
          rw [union_singleton]
          exact ht _ hj z hz
        rw [← union_singleton]
        exact liftRow_union i h y hy

theorem upper_of_insert (h : ∀ i ∈ V, ∀ s ∈ F, insert i s ∈ F) : upperOn V F := by
  intro s hs t ht hst
  have hall (x : Finset α) (hx : x ⊆ V) : s ∪ x ∈ F := by
    induction x using Finset.induction_on with
    | empty => rwa [union_empty]
    | @insert i x _ ih =>
      rw [union_insert]
      exact h i (hx (mem_insert_self _ _)) _ (ih ((subset_insert i x).trans hx))
  simpa only [union_eq_right.mpr hst] using hall t (mem_powerset.mp ht)

/-- All subsets obtained by adding some of the new elements to x. -/
def raisedInterval (f : Finset α → Finset α) (x : Finset α) : Finset (Finset α) :=
  ((f x \ x).powerset).image fun u => x ∪ u

theorem raisedInterval_card (f : Finset α → Finset α) (x : Finset α) :
    (raisedInterval f x).card = 2 ^ (f x \ x).card := by
  have hd {u : Finset α} (hu : u ∈ (f x \ x).powerset) : Disjoint x u :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (mem_powerset.mp hu hj)).2 hi
  have hi : Set.InjOn (fun u : Finset α => x ∪ u) ↑(f x \ x).powerset := by
    intro u hu v hv he
    have h := congrArg (fun z : Finset α => z \ x) he
    simpa only [union_sdiff_cancel_left (hd hu),union_sdiff_cancel_left (hd hv)] using h
  rw [raisedInterval,card_image_of_injOn hi,card_powerset]

theorem raisedInterval_bounds {f : Finset α → Finset α} {x z : Finset α} (hx : x ⊆ f x)
    (hz : z ∈ raisedInterval f x) : x ⊆ z ∧ z ⊆ f x := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  exact ⟨subset_union_left,union_subset hx ((mem_powerset.mp hu).trans sdiff_subset)⟩

/-- The intervals belonging to distinct original rows are disjoint,
since a common member would force both original rows to contain one another. -/
theorem raisedInterval_pack {f : Finset α → Finset α}
    (hb : ∀ x ∈ F, x ⊆ f x ∧ f x ⊆ V)
    (hr : ∀ x ∈ F, ∀ a ∈ F, a ⊆ f x → a ⊆ x) :
    (∑ x ∈ F, 2 ^ (f x \ x).card : ℕ) ≤ (Up V F).card := by
  have hd : (↑F : Set (Finset α)).PairwiseDisjoint (raisedInterval f) := by
    intro x hx y hy ne
    refine disjoint_left.mpr fun z hzx hzy => ne ?_
    obtain ⟨x₁,x₂⟩ := raisedInterval_bounds (hb _ hx).1 hzx
    obtain ⟨y₁,y₂⟩ := raisedInterval_bounds (hb _ hy).1 hzy
    exact Subset.antisymm (hr y hy x hx (x₁.trans y₂)) (hr x hx y hy (y₁.trans x₂))
  have hs : F.biUnion (raisedInterval f) ⊆ Up V F := by
    refine biUnion_subset.mpr fun x hx z hz => ?_
    obtain ⟨h₁,h₂⟩ := raisedInterval_bounds (hb _ hx).1 hz
    exact mem_filter.mpr ⟨mem_powerset.mpr (h₂.trans (hb _ hx).2),x,hx,h₁⟩
  simpa only [card_biUnion hd,raisedInterval_card] using card_le_card hs

/-- Raising to an upper family preserves cardinality. The row increments
have an exponential budget given by the original upward closure. -/
theorem raise_family (hf : F ⊆ V.powerset) (hu : UC F) :
    ∃ G ⊆ V.powerset, upperOn V G ∧ G.card = F.card ∧
      ∃ h : Finset α → ℕ, (∑ x ∈ F, 2 ^ h x : ℕ) ≤ (Up V F).card ∧
        mass V G = mass V F + 2 * ∑ x ∈ F, (h x : ℝ) := by
  obtain ⟨f,hb,hr,_,ht⟩ := raising_map hf hu V Subset.rfl
  have hi : Set.InjOn f ↑F := by
    intro x hx y hy he
    exact Subset.antisymm (hr y hy x hx (by rw [← he]; exact (hb x hx).1))
      (hr x hx y hy (by rw [he]; exact (hb y hy).1))
  refine ⟨F.image f,?_,upper_of_insert ht,card_image_of_injOn hi,fun x => (f x \ x).card,
    raisedInterval_pack hb hr,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_powerset.mpr (hb _ hx).2
  · rw [mass,mass,sum_image hi,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [← card_sdiff_add_card_eq_card (hb _ hx).1,Nat.cast_add]
    ring

end Trigger
