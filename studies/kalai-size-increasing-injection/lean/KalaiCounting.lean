import KalaiBoards

/-! ## Counting strict boards by their diagonals
L i records the allowed columns of row i. This lets us count all strict
boards and those avoiding one cell by the same row product. -/
namespace Kalai
open Finset

def row (S : Board) (i : I) : Finset I := univ.filter fun j => (i,j) ∈ S
def active (S : Board) : Finset I := univ.filter fun i => (i,i) ∈ S

def choices (P L : Finset I) (i : I) : Finset (Finset I) :=
  if i ∈ P then L.powerset.filter fun R => P ⊆ R
  else (L.erase i).powerset.erase (univ.erase i)

def restricted (L : I → Finset I) : Finset Board :=
  big.filter fun S => ∀ i j : I, (i,j) ∈ S → j ∈ L i

@[simp] theorem mem_row {i j : I} {S : Board} : j ∈ row S i ↔ (i,j) ∈ S := by
  simp [row]

theorem split_rows (L : I → Finset I) (S : Board) (P : Finset I) :
    S ∈ (restricted L).filter (fun T => active T = P) ↔
      ∀ i, row S i ∈ choices P (L i) i := by
  simp only [restricted, big, mem_filter, mem_univ, true_and, Strict, Loose]
  constructor
  · rintro ⟨⟨⟨l,h⟩,r⟩,rfl⟩ i
    have a : row S i ⊆ L i := fun j hj => r i j (mem_row.mp hj)
    unfold choices
    split
    · rename_i hi
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr a, fun j hj => ?_⟩
      exact mem_row.mpr (h i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    · rename_i hi
      have ni : (i,i) ∉ S := fun hm => hi (mem_filter.mpr ⟨mem_univ _,hm⟩)
      apply mem_erase.mpr
      constructor
      · intro e
        apply ni
        apply l
        intro j hj
        rw [← mem_row, e]
        exact mem_erase.mpr ⟨hj,mem_univ _⟩
      · apply mem_powerset.mpr
        intro j hj
        exact mem_erase.mpr ⟨by rintro rfl; exact ni (mem_row.mp hj), a hj⟩
  · intro h
    have spec (i : I) : (i ∈ P ∧ row S i ⊆ L i ∧ P ⊆ row S i) ∨
        (i ∉ P ∧ row S i ≠ univ.erase i ∧ row S i ⊆ (L i).erase i) := by
      specialize h i
      unfold choices at h
      split at h
      · exact .inl ⟨by assumption,mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩
      · exact .inr ⟨by assumption,(mem_erase.mp h).1,mem_powerset.mp (mem_erase.mp h).2⟩
    have eq (i : I) : (i,i) ∈ S ↔ i ∈ P := by
      rw [← mem_row]
      rcases spec i with ⟨hi,_,a⟩|⟨hi,_,a⟩
      · exact ⟨fun _ => hi, fun _ => a hi⟩
      · exact ⟨fun h' => False.elim ((mem_erase.mp (a h')).1 rfl),fun h' => (hi h').elim⟩
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro i hi
      rcases spec i with ⟨a,_⟩|⟨_,hne,a⟩
      · exact (eq i).mpr a
      · exfalso
        apply hne
        exact Subset.antisymm (fun j hj => mem_erase.mpr ⟨(mem_erase.mp (a hj)).1,mem_univ _⟩)
          (fun j hj => mem_row.mpr (hi j (mem_erase.mp hj).1))
    · intro i j hi hj
      rcases spec i with ⟨_,_,a⟩|⟨hn,_⟩
      · exact mem_row.mp (a ((eq j).mp hj))
      · exact (hn ((eq i).mp hi)).elim
    · intro i j hj
      rcases spec i with ⟨_,a,_⟩|⟨_,_,a⟩
      · exact a (mem_row.mpr hj)
      · exact (mem_erase.mp (a (mem_row.mpr hj))).2
    · ext i
      simp [active,eq]

theorem row_product (L : I → Finset I) :
    (restricted L).card = ∑ P : Finset I, ∏ i, (choices P (L i) i).card := by
  rw [card_eq_sum_card_fiberwise (f := active) (t := univ) (by intro a _; exact mem_univ _)]
  apply sum_congr rfl
  intro P _
  rw [← Fintype.card_piFinset (fun i => choices P (L i) i)]
  let merge (f : I → Finset I) : Board := univ.filter fun ij => ij.2 ∈ f ij.1
  have hm (f : I → Finset I) : row (merge f) = f := by
    funext i
    ext j
    simp [merge]
  apply card_bij' (fun S _ => row S) (fun f _ => merge f)
  · intro S h
    exact Fintype.mem_piFinset.mpr ((split_rows L S P).mp h)
  · intro f h
    rw [split_rows, hm]
    exact Fintype.mem_piFinset.mp h
  · intro S _
    ext ⟨i,j⟩
    simp [merge]
  · intro f _
    exact hm f

theorem interval (P L : Finset I) :
    (L.powerset.filter fun R => P ⊆ R).card =
      if P ⊆ L then 2^(L.card - P.card) else 0 := by
  split
  · rename_i h
    rw [← card_sdiff_of_subset h, ← card_powerset]
    apply card_bij' (fun R _ => R \ P) (fun W _ => P ∪ W)
    · intro R hr
      apply mem_powerset.mpr
      exact sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hr).1) (Subset.refl _)
    · intro W hw
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset h
        (Subset.trans (mem_powerset.mp hw) sdiff_subset)),subset_union_left⟩
    · intro R hr
      have := (mem_filter.mp hr).2
      ext j
      simp only [mem_union, mem_sdiff]
      exact ⟨fun x => x.elim (fun a => this a) (fun b => b.1),
             fun hj => or_iff_not_imp_left.mpr fun e => ⟨hj,e⟩⟩
    · intro W hw
      have := mem_powerset.mp hw
      ext j
      simp only [mem_sdiff, mem_union]
      exact ⟨fun x => x.1.resolve_left x.2,fun x => ⟨.inr x,(mem_sdiff.mp (this x)).2⟩⟩
  · rename_i h
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro R hr
    exact h (Subset.trans (mem_filter.mp hr).2 (mem_powerset.mp (mem_filter.mp hr).1))

def factor (P : Finset I) (i : I) : ℕ :=
  if i ∈ P then 2^(6 - P.card) else 31

def factorMiss (P : Finset I) (i j : I) : ℕ :=
  if i ∈ P then (if j ∈ P then 0 else 2^(5 - P.card)) else 16

theorem card_choices (P : Finset I) (i : I) :
    (choices P univ i).card = factor P i := by
  unfold factor choices
  split
  · rw [interval, ite_eq_left (subset_univ _)]
    rfl
  · rw [card_erase_eq_ite,ite_eq_left (mem_powerset.mpr (Subset.refl _)),card_powerset,
      card_erase_eq_ite, ite_eq_left (mem_univ _)]
    rfl

theorem card_miss (P : Finset I) (i j : I) (hne : i ≠ j) :
    (choices P (univ.erase j) i).card = factorMiss P i j := by
  unfold factorMiss choices
  split
  · rw [interval, card_erase_eq_ite, ite_eq_left (mem_univ _)]
    by_cases hj : j ∈ P
    · have h : ¬P ⊆ univ.erase j := fun e => (mem_erase.mp (e hj)).1 rfl
      rw [ite_eq_right h,ite_eq_left hj]
    · have h : P ⊆ univ.erase j := by
        intro x hx
        exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩
      rw [ite_eq_left h, ite_eq_right hj]
      rfl
  · have h : univ.erase i ∉ ((univ.erase j).erase i).powerset := by
      intro g
      have hj := mem_powerset.mp g (mem_erase.mpr ⟨hne.symm,mem_univ j⟩)
      exact (mem_erase.mp (mem_erase.mp hj).2).1 rfl
    rw [erase_eq_of_notMem h,card_powerset,card_erase_eq_ite,
        ite_eq_left (mem_erase.mpr ⟨hne,mem_univ i⟩),card_erase_eq_ite, ite_eq_left (mem_univ j)]
    rfl

def total : ℕ := ∑ P : Finset I, ∏ i, factor P i
def missing (i j : I) : ℕ :=
  ∑ P : Finset I, ∏ k, if k = i then factorMiss P i j else factor P k

set_option maxHeartbeats 4000000 in
theorem checkTotal : total = 10239377346 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem checkMissing : missing 0 1 = 5099040720 := by decide +kernel

theorem permute (e : I ≃ I) (i j : I) : missing i j = missing (e i) (e j) := by
  apply Fintype.sum_equiv (Equiv.finsetCongr e)
  intro P
  apply Fintype.prod_equiv e
  intro k
  change (if k = i then factorMiss P i j else factor P k) =
    (if e k = e i then factorMiss (P.map e.toEmbedding) (e i) (e j)
     else factor (P.map e.toEmbedding) (e k))
  simp [factorMiss,factor]

theorem bigCard : big.card = 10239377346 := by
  have h : restricted (fun _ => univ) = big := by
    ext S
    simp [restricted]
  rw [← h, row_product]
  simp only [card_choices]
  exact checkTotal

theorem missingCard (i j : I) (hne : i ≠ j) :
    (big.filter fun S => (i,j) ∉ S).card = 5099040720 := by
  let L : I → Finset I := fun k => if k = i then univ.erase j else univ
  have h : (big.filter fun S => (i,j) ∉ S) = restricted L := by
    ext S
    simp only [restricted,mem_filter]
    constructor
    · rintro ⟨hs,hn⟩
      refine ⟨hs,fun k l hkl => ?_⟩
      unfold L
      split
      · subst k
        exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩
      · exact mem_univ _
    · rintro ⟨hs,hm⟩
      exact ⟨hs, fun hij => by have := hm i j hij; simp [L] at this⟩
  rw [h, row_product]
  have w : (∑ P : Finset I, ∏ k, (choices P (L k) k).card) = missing i j := by
    apply sum_congr rfl
    intro P _
    apply prod_congr rfl
    intro k _
    dsimp [L]
    split
    · subst k
      exact card_miss P i j hne
    · exact card_choices P k
  rw [w]
  let e := Equiv.swap i 0
  have a : e i = 0 := Equiv.swap_apply_left _ _
  have b : e j ≠ 0 := a ▸ e.injective.ne hne.symm
  rw [permute e, a, permute (Equiv.swap (e j) 1), Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne b.symm (by decide : (0:I) ≠ 1)]
  exact checkMissing

end Kalai
