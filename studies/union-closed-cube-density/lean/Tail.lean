import Split
import Layers

/-! # Bounds on rows contained in a block, after removing the empty row -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] {F : Finset (Finset α)}

theorem clean_family (hu : UC F) (ht : Thin F) :
    UC (F.erase ∅) ∧ Thin (F.erase ∅) ∧ ∅ ∉ F.erase ∅ := by
  refine ⟨?_,?_,notMem_erase _ _⟩
  · intro x hx y hy
    obtain ⟨hx',hx⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨fun e => hx' (eq_empty_of_forall_notMem fun i hi => by
      have : i ∈ x ∪ y := mem_union_left _ hi
      rw [e] at this
      exact notMem_empty _ this),hu x hx y (mem_erase.mp hy).2⟩
  · intro V hv
    obtain ⟨j,hj,h⟩ := ht V hv
    have he : link (under V (F.erase ∅)) j = link (under V F) j := by
      unfold link
      congr 1
      ext s
      simp only [under,mem_filter,mem_erase]
      exact ⟨fun a => ⟨⟨a.1.1.2,a.1.2⟩,a.2⟩,fun a =>
        ⟨⟨⟨ne_empty_of_mem a.2,a.1.1⟩,a.1.2⟩,a.2⟩⟩
    exact ⟨j,hj,by rwa [he]⟩

theorem link_gap {V : Finset α} {B : Finset (Finset α)}
    (hb : B ⊆ V.powerset) (ht : tiny V B) :
    3 * (B.card:ℝ) + 1 ≤ (2:ℝ)^V.card := by
  have hle : B ⊆ Up V B := fun s hs => mem_filter.mpr ⟨hb hs,s,hs,Subset.rfl⟩
  have le : (B.card:ℝ) ≤ (Up V B).card := by exact_mod_cast card_le_card hle
  unfold tiny at ht
  have e : 3 * B.card < 2 ^ V.card := by
    exact_mod_cast (show 3 * (B.card:ℝ) < (2:ℝ)^V.card by linarith)
  exact_mod_cast Nat.succ_le_of_lt e

theorem block_size (hu : UC F) (ht : Thin F) (he : ∅ ∉ F) (V : Finset α) :
    3 * ((under V F).card : ℝ) + 1 ≤ (2:ℝ)^V.card := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|hv
    · have : under ∅ F = ∅ := by
        refine eq_empty_of_forall_notMem fun s hs => ?_
        obtain ⟨a,b⟩ := mem_filter.mp hs
        exact he ((subset_empty.mp b) ▸ a)
      simp [this]
    obtain ⟨j,hj,hl⟩ := ht V hv
    obtain ⟨hb,_,sz,_,_⟩ := slice_data hu hj
    have a := ih _ (erase_ssubset hj)
    rw [sz,Nat.cast_add,← card_erase_add_one hj,pow_succ]
    linarith [link_gap hb hl]

theorem block_empty (hu : UC F) (ht : Thin F) (he : ∅ ∉ F)
    {V : Finset α} (hv : V.card ≤ 2) : under V F = ∅ := by
  have h := block_size hu ht he V
  by_contra hn
  have h₀ := card_pos.mpr (ne_empty_iff_nonempty.mp hn)
  obtain ⟨j,hj,hl⟩ := ht V (by
    by_contra no
    have eq : V = ∅ := not_nonempty_iff_eq_empty.mp no
    rw [eq,card_empty,pow_zero] at h
    rw [eq] at h₀
    linarith [(Nat.cast_pos (α := ℝ)).mpr h₀])
  obtain ⟨hb,_,sz,_,_⟩ := slice_data hu hj
  have a := block_size hu ht he (V.erase j)
  have b := link_gap hb hl
  have ct := card_erase_add_one hj
  have c : (2:ℝ)^(V.erase j).card ≤ 2 := by
    have : (V.erase j).card = 0 ∨ (V.erase j).card = 1 := by omega
    rcases this with ht|ht <;> norm_num [ht]
  rw [sz] at h₀
  have e : (1:ℝ) ≤ ((under (V.erase j) F).card:ℝ) + (link (under V F) j).card :=
    by exact_mod_cast h₀
  linarith

/-- For the last layers, the deficit of one unit on each smaller cube
preserves the constant term and adds a correction linear in the dimension. -/
theorem tail16 (hu : UC F) (ht : Thin F) (he : ∅ ∉ F) (V : Finset α)
    (hv : 2 ≤ V.card) :
    16/3 * (under V F).card - 10/9 * (2:ℝ)^V.card + (4*(V.card:ℝ)+32)/9 ≤
      mass V (under V F) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases hv.eq_or_lt with e|e
    · rw [block_empty hu ht he (le_of_eq e.symm), ← e]
      norm_num [mass]
    obtain ⟨j,hj,hl⟩ := ht V (card_pos.mp (by omega))
    obtain ⟨hb,hc,sz,eq,_⟩ := slice_data hu hj
    have a := card_erase_add_one hj
    have prev := ih _ (erase_ssubset hj) (by omega)
    have r := block_size hu ht he (V.erase j)
    have b := link_gap hb hl
    have y := (layer_bound_all hb hl hc).1
    rw [eq,sz,← a,pow_succ,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith only [prev,r,b,y]

theorem tail13 (hu : UC F) (ht : Thin F) (he : ∅ ∉ F) (V : Finset α)
    (hv : 3 ≤ V.card) :
    13/3 * (under V F).card - 29/36 * (2:ℝ)^V.card + (4*(V.card:ℝ)+28)/9 ≤
      mass V (under V F) := by
  obtain ⟨j,hj,hl⟩ := ht V (card_pos.mp (by omega))
  obtain ⟨hb,hc,sz,eq,_⟩ := slice_data hu hj
  have a := card_erase_add_one hj
  have prev := tail16 hu ht he (V.erase j) (by omega)
  have y := (layer_bound_all hb hl hc).2.1
  rw [eq,sz,← a,pow_succ,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [prev,y]

theorem tail10 (hu : UC F) (ht : Thin F) (he : ∅ ∉ F) (V : Finset α)
    (hv : 4 ≤ V.card) :
    10/3 * (under V F).card - 19/36 * (2:ℝ)^V.card + (4*(V.card:ℝ)+24)/9 ≤
      mass V (under V F) := by
  obtain ⟨j,hj,hl⟩ := ht V (card_pos.mp (by omega))
  obtain ⟨hb,hc,sz,eq,_⟩ := slice_data hu hj
  have a := card_erase_add_one hj
  have prev := tail13 hu ht he (V.erase j) (by omega)
  have y := (layer_bound_all hb hl hc).2.2.1
  rw [eq,sz,← a,pow_succ,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [prev,y]

theorem tail7 (hu : UC F) (ht : Thin F) (he : ∅ ∉ F) (V : Finset α)
    (hv : 5 ≤ V.card) :
    7/3 * (under V F).card - 47/144 * (2:ℝ)^V.card + (4*(V.card:ℝ)+20)/9 ≤
      mass V (under V F) := by
  obtain ⟨j,hj,hl⟩ := ht V (card_pos.mp (by omega))
  obtain ⟨hb,hc,sz,eq,_⟩ := slice_data hu hj
  have a := card_erase_add_one hj
  have prev := tail10 hu ht he (V.erase j) (by omega)
  have y := (layer_bound_all hb hl hc).2.2.2.1
  rw [eq,sz,← a,pow_succ,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [prev,y]

theorem tail4 (hu : UC F) (ht : Thin F) (he : ∅ ∉ F) (V : Finset α)
    (hv : 6 ≤ V.card) :
    4/3 * (under V F).card - 7/36 * (2:ℝ)^V.card + (4*(V.card:ℝ)+16)/9 ≤
      mass V (under V F) := by
  obtain ⟨j,hj,hl⟩ := ht V (card_pos.mp (by omega))
  obtain ⟨hb,hc,sz,eq,_⟩ := slice_data hu hj
  have a := card_erase_add_one hj
  have prev := tail7 hu ht he (V.erase j) (by omega)
  have y := (layer_bound_all hb hl hc).2.2.2.2
  rw [eq,sz,← a,pow_succ,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [prev,y]

end
end Trigger
