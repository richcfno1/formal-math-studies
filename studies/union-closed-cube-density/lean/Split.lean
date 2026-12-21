import Cube

/-! # Slicing a family and summing deficits by coordinate -/

namespace Trigger
open Finset
variable {α : Type} [LinearOrder α] {V : Finset α} {F : Finset (Finset α)} {j : α}

/-- Restriction to the lower layer amounts to removing j from the ground set. -/
theorem slice_low (V : Finset α) (F : Finset (Finset α)) (j : α) :
    (under V F).filter (fun s => j ∉ s) = under (V.erase j) F := by
  ext s
  simp only [under,mem_filter,subset_erase,and_assoc]

theorem slice_high (V : Finset α) (F : Finset (Finset α)) (j : α) :
    link (under V F) j ⊆ (V.erase j).powerset := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_powerset.mpr (erase_subset_erase _ (mem_filter.mp (mem_filter.mp hy).1).2)

theorem slice_uc (hu : UC F) (V : Finset α) (j : α) :
    UC (link (under V F) j) := by
  intro x hx y hy
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  obtain ⟨hs',hj⟩ := mem_filter.mp hs
  obtain ⟨hsF,hsV⟩ := mem_filter.mp hs'
  obtain ⟨htF,htV⟩ := mem_filter.mp (mem_filter.mp ht).1
  refine mem_image.mpr ⟨s ∪ t,?_,erase_union_distrib _ _ _⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu _ hsF _ htF,union_subset hsV htV⟩,mem_union_left _ hj⟩

theorem slice_injective (F : Finset (Finset α)) (j : α) :
    Set.InjOn (fun s : Finset α => s.erase j) ↑(F.filter fun s => j ∈ s) := by
  intro s hs t ht he
  have e := congrArg (insert j) he
  simpa only [insert_erase (mem_filter.mp hs).2,insert_erase (mem_filter.mp ht).2] using e

theorem slice_size (F : Finset (Finset α)) (j : α) :
    (link F j).card = (F.filter fun s => j ∈ s).card :=
  card_image_of_injOn (slice_injective F j)

/-- A high row loses one element on the reduced cube, whereas a low row
retains all its elements. -/
theorem slice_mass (hj : j ∈ V) (F : Finset (Finset α)) :
    mass V (under V F) = mass (V.erase j) (under (V.erase j) F) +
      mass (V.erase j) (link (under V F) j) + ((link (under V F) j).card : ℝ) -
      ((under (V.erase j) F).card : ℝ) := by
  let A := (under V F).filter fun s => j ∈ s
  let R := under (V.erase j) F
  have hv : ((V.erase j).card : ℝ) + 1 = V.card := by
    exact_mod_cast card_erase_add_one hj
  have eq : mass V A + mass V R = mass V (under V F) := by
    unfold R A mass
    rw [← slice_low]
    exact sum_filter_add_sum_filter_not (under V F) (fun s => j ∈ s) _
  have low : mass V R = mass (V.erase j) R - (R.card : ℝ) := by
    have he : (R.card : ℝ) = ∑ _s ∈ R, (1 : ℝ) := by simp
    rw [mass,mass,he,← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    linarith only [hv]
  have high : mass V A = mass (V.erase j) (link (under V F) j) + (A.card : ℝ) := by
    have he : (A.card : ℝ) = ∑ _s ∈ A, (1 : ℝ) := by simp
    rw [mass,mass,link,sum_image (slice_injective _ _),he]
    change _ = (∑ s ∈ A, (2 * ((s.erase j).card : ℝ) - ((V.erase j).card : ℝ))) +
      ∑ _s ∈ A, (1 : ℝ)
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    have hs' : ((s.erase j).card : ℝ) + 1 = s.card := by
      exact_mod_cast card_erase_add_one (mem_filter.mp hs).2
    linarith only [hv,hs']
  rw [← eq,low,high,slice_size]
  unfold R A
  ring

theorem slice_data (hu : UC F) (hj : j ∈ V) :
    let R := under (V.erase j) F
    let B := link (under V F) j
    B ⊆ (V.erase j).powerset ∧ UC B ∧ (under V F).card = R.card + B.card ∧
      mass V (under V F) = mass (V.erase j) R + mass (V.erase j) B +
        (B.card : ℝ) - (R.card : ℝ) ∧
      B.card = ((under V F).filter fun s => j ∈ s).card := by
  refine ⟨slice_high V F j,slice_uc hu V j,?_,slice_mass hj F,slice_size _ _⟩
  rw [← slice_low,slice_size,add_comm]
  exact (card_filter_add_card_filter_not (fun s => j ∈ s)).symm

/-- Deleting the empty row cannot turn strict scarcity into a positive
column deficit. This also covers the case when the row was already absent. -/
theorem scarce_column (hs : Scarce F) (j : α) :
    2 * (((F.erase ∅).filter fun s => j ∈ s).card : ℝ) - ((F.erase ∅).card : ℝ) ≤ 0 := by
  have he : (F.erase ∅).filter (fun s => j ∈ s) = F.filter (fun s => j ∈ s) := by
    ext s
    rw [mem_filter,mem_erase,mem_filter]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨ne_empty_of_mem h.2,h.1⟩,h.2⟩⟩
  rw [he,sub_nonpos]
  have hc : 2 * (F.filter fun s => j ∈ s).card ≤ (F.erase ∅).card := by
    have hh := hs j
    by_cases hz : ∅ ∈ F
    · have ha := card_erase_add_one hz
      omega
    · rw [erase_eq_of_notMem hz]
      exact hh.le
  exact_mod_cast hc

theorem mass_columns [Fintype α] (F : Finset (Finset α)) :
    mass (univ : Finset α) F =
      ∑ j : α, (2 * ((F.filter fun s => j ∈ s).card : ℝ) - (F.card : ℝ)) := by
  have eq : (∑ j : α, ((F.filter fun s => j ∈ s).card : ℝ)) =
      ∑ s ∈ F, (s.card : ℝ) := by
    have hn : (∑ j : α, (F.filter fun s => j ∈ s).card) = ∑ s ∈ F, s.card := by
      simp only [card_filter]
      rw [sum_comm]
      simp only [← card_filter,filter_mem_eq_inter,univ_inter]
    exact_mod_cast hn
  rw [mass,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,eq]
  simp only [sum_const,nsmul_eq_mul,mul_comm]

theorem total_scarce [Fintype α] (hs : Scarce F) :
    mass (univ : Finset α) (F.erase ∅) ≤ 0 ∧
      ∀ j : α, mass (univ : Finset α) (F.erase ∅) -
        (2 * (((F.erase ∅).filter fun s => j ∈ s).card : ℝ) - ((F.erase ∅).card : ℝ)) ≤ 0 := by
  rw [mass_columns]
  refine ⟨sum_nonpos fun j _ => scarce_column hs j,?_⟩
  intro j
  rw [← sum_erase_eq_sub (mem_univ j)]
  exact sum_nonpos fun i _ => scarce_column hs i

end Trigger
