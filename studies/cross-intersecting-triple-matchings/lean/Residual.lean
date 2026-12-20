import Grid

/-! Counting the remaining classes on the 3 × 3 array. -/
namespace Cross
open Finset
variable {V : Type} [DecidableEq V] {F : Family V}
variable {C D T : Class V} {U W X : Block V}

def rest (F : Family V) (C D : Class V) := (F.erase C).erase D

theorem rest_mem : T ∈ rest F C D ↔ T ≠ D ∧ T ≠ C ∧ T ∈ F := by
  simp [rest]

theorem rest_sub : rest F C D ⊆ F := fun _ h => (rest_mem.mp h).2.2

theorem rest_card (c : C ∈ F) (d : D ∈ F) (n : C ≠ D) :
    F.card = (rest F C D).card + 2 := by
  have j := card_pos.mpr (show (F.erase C).Nonempty from ⟨D,mem_erase.mpr ⟨n.symm,d⟩⟩)
  rw [rest,card_erase_of_mem (mem_erase.mpr ⟨n.symm,d⟩),card_erase_of_mem c]
  rw [card_erase_of_mem c] at j
  omega

theorem rest_score (c : C ∈ F) (d : D ∈ F) (n : C ≠ D) :
    score (rest F C D) + D.card*(D.card-1) + C.card*(C.card-1) = score F := by
  rw [rest,score_drop (mem_erase.mpr ⟨n.symm,d⟩),score_drop c]

omit [DecidableEq V] in
theorem pair_score (R : Family V) (p : ∀ T ∈ R, T.card = 2) : score R = R.card*2 := by
  unfold score
  calc
    _ = ∑ _ ∈ R, 2 := sum_congr rfl fun T t => by rw [p T t]
    _ = _ := by simp

theorem count_rest (h : Valid 3 F) {R : Family V} (r : R ⊆ F) :
    score R + 6*R.card = 4*(R.biUnion id).card ∧ (R.biUnion id).card ≤ 3*R.card := by
  rw [h.blocks r]
  have b : (∑ _ ∈ R, 6) = 6*R.card := by simp [mul_comm]
  constructor
  · rw [score,← b,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro C c
    have l := h.many (r c)
    have u := h.small (r c)
    interval_cases C.card <;> decide
  · calc
      _ ≤ ∑ _ ∈ R, 3 := sum_le_sum fun _ t => h.small (r t)
      _ = _ := by simp [mul_comm]

theorem full_rest (h : Valid 3 F) {R : Family V} (r : R ⊆ F)
    (a : 8 < score R) (b : (R.biUnion id).card ≤ 6) :
    R.card = 2 ∧ (∀ T ∈ R, T.card = 3) ∧ score R = 12 := by
  obtain ⟨e,q⟩ := count_rest h r
  have bound : R.card = 2 := by omega
  refine ⟨bound,?_,by omega⟩
  intro T t
  have y := h.small (r t)
  have p : R.erase T ⊆ F := (erase_subset _ _).trans r
  obtain ⟨_,f⟩ := count_rest h p
  rw [card_erase_of_mem t,h.blocks p] at f
  rw [h.blocks r,← sum_erase_add _ _ t] at e
  omega

namespace Grid
variable (g : Grid C U W)
include g

theorem twelve (h : Valid 3 F) (c : C ∈ F) (d : D ∈ F) (u : U ∈ D) (w : W ∈ D) :
    ((rest F C D).biUnion id).card ≤ 12 := by
  have s : (rest F C D).biUnion id ⊆ both.image (line g.f) := by
    intro X z
    obtain ⟨T,t,x⟩ := mem_biUnion.mp z
    obtain ⟨td,tc,t'⟩ := rest_mem.mp t
    obtain ⟨v,rfl,p,q⟩ := g.encode_both h c d t' tc.symm td u w x
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,p,q⟩,rfl⟩
  exact (card_le_card s).trans (card_image_le.trans both_card.le)

theorem column (h : Valid 3 F) (c : C ∈ F) (d : D ∈ F) (n : C ≠ D)
    (u : U ∈ D) (w : W ∈ D) (b : D.card = 3) :
    D = col.image (line g.f) := by
  apply eq_of_subset_of_card_le
  · intro X x
    by_cases z : X=U
    · exact mem_image.mpr ⟨const 0,by decide,(z.trans g.first).symm⟩
    by_cases y : X=W
    · exact mem_image.mpr ⟨const 1,by decide,(y.trans g.second).symm⟩
    exact mem_image.mpr ⟨const 2,by decide,(g.last h c d n u w x z y).symm⟩
  · rw [b]
    exact card_image_le.trans (by decide : col.card ≤ 3)

theorem rem_subset (h : Valid 3 F) (c : C ∈ F) (d : D ∈ F) (n : C ≠ D)
    (u : U ∈ D) (w : W ∈ D) (b : D.card = 3) :
    (rest F C D).biUnion id ⊆ (plus ∪ minus).image (line g.f) := by
  intro X z
  obtain ⟨T,t,x⟩ := mem_biUnion.mp z
  obtain ⟨td,tc,t'⟩ := rest_mem.mp t
  obtain ⟨v,e,p,q⟩ := g.encode_both h c d t' tc.symm td u w x
  have m : line g.f (const 2) ∈ D := by
    rw [g.column h c d n u w b]
    exact mem_image_of_mem _ (by decide : const 2 ∈ col)
  have l : uses v 2 := by
    apply line_const g.inj
    rw [← e]; exact h.meet t' d td x m
  exact mem_image.mpr ⟨v,all_three v p q l,e.symm⟩

theorem diagonal (h : Valid 3 F) (t : T ∈ F) (z : T.card = 3)
    (s : T ⊆ (plus ∪ minus).image (line g.f)) :
    T = plus.image (line g.f) ∨ T = minus.image (line g.f) := by
  by_cases a : T ⊆ plus.image (line g.f)
  · left
    exact eq_of_subset_of_card_le a (by rw [z]; exact card_image_le.trans (by decide))
  right
  refine eq_of_subset_of_card_le ?_ (by rw [z]; exact card_image_le.trans (by decide))
  obtain ⟨Y,y,e⟩ := not_subset.mp a
  obtain ⟨w,r,rfl⟩ := mem_image.mp (s y)
  have p : w ∈ minus := (mem_union.mp r).resolve_left (fun j => e (mem_image_of_mem _ j))
  intro X x
  by_cases eq : X = line g.f w
  · rw [eq]; exact mem_image_of_mem _ p
  obtain ⟨v,q,rfl⟩ := mem_image.mp (s x)
  rcases mem_union.mp q with j|j
  · obtain ⟨i,iv,iw⟩ := meet_lines (f := g.f) j p
    exact (disjoint_left.mp (h.apart t x y eq) iv iw).elim
  · exact mem_image_of_mem _ j

theorem two_triples (h : Valid 3 F) (c : C ∈ F) (d : D ∈ F) (n : C ≠ D)
    (u : U ∈ D) (w : W ∈ D) (a : C.card = 3) (b : D.card = 3) (big : 20 < score F) :
    score F = 24 ∧ Affine F := by
  have s := g.rem_subset h c d n u w b
  have le : ((rest F C D).biUnion id).card ≤ 6 :=
    (card_le_card s).trans (card_image_le.trans six_card.le)
  have e := rest_score c d n
  rw [a,b] at e
  obtain ⟨r,full,p⟩ := full_rest h rest_sub (by omega) le
  refine ⟨by omega,g.f,g.inj,eq_of_subset_of_card_le ?_ ?_⟩
  · intro T t
    by_cases q : T=C
    · exact mem_insert.mpr (Or.inl (q.trans g.full))
    by_cases j : T=D
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl
        (j.trans (g.column h c d n u w b)))))
    have m : T ∈ rest F C D := rest_mem.mpr ⟨j,q,t⟩
    have both := g.diagonal h t (full _ m) fun _ x => s (mem_biUnion.mpr ⟨T,m,x⟩)
    simp only [plane,mem_insert,mem_singleton]
    exact Or.inr (Or.inr both)
  · rw [rest_card c d n,r]
    exact four_le _

end Grid
end Cross
