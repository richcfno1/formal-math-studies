import Law
import Single
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Bounding the number of intersections by flags computed separately -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] [Fintype α] {C : Finset α → Finset α}

variable {D : Finset α → Finset α}

def joint (C D : Finset α → Finset α) (s : Finset α) : Finset α :=
  C s ∩ D s

def intersections (C D : Finset α → Finset α) : Finset (Finset α) :=
  (rows C ×ˢ rows D).image fun xy => xy.1 ∩ xy.2

def overlap (C D : Finset α → Finset α) : ℝ :=
  ∑ s : Finset α, 1 / 2 ^ (flags C s ∩ flags D s).card

omit [Fintype α] in
theorem joint_closed (h : ClosedMap C) (g : ClosedMap D) : ClosedMap (joint C D) := by
  have ex (s : Finset α) : s ⊆ joint C D s := subset_inter (h.1 s) (g.1 s)
  refine ⟨ex, fun s t hs => inter_subset_inter (h.2.1 s t hs) (g.2.1 s t hs), ?_⟩
  intro s
  refine Subset.antisymm (inter_subset_inter ?_ ?_) (ex _)
  · simpa only [h.2.2] using h.2.1 (joint C D s) (C s) inter_subset_left
  · simpa only [g.2.2] using g.2.1 (joint C D s) (D s) inter_subset_right

theorem joint_rows (h : ClosedMap C) (g : ClosedMap D) :
    rows (joint C D) = intersections C D := by
  ext s
  constructor
  · intro hs
    exact mem_image.mpr ⟨(C s,D s), mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,h.2.2 s⟩, mem_filter.mpr ⟨mem_univ _,g.2.2 s⟩⟩,
      (mem_filter.mp hs).2⟩
  · intro hs
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hs
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    refine mem_filter.mpr ⟨mem_univ _,Subset.antisymm
      (inter_subset_inter ?_ ?_) ((joint_closed h g).1 _)⟩
    · simpa only [(mem_filter.mp hx).2] using h.2.1 (x ∩ y) x inter_subset_left
    · simpa only [(mem_filter.mp hy).2] using g.2.1 (x ∩ y) y inter_subset_right

theorem flag_comp (h : ClosedMap C) (s : Finset α) (j : α)
    (u : Finset α) (hu : u ⊆ C s) (hj : j ∈ C (before s u j)) :
    j ∈ flags C s := by
  rw [flag_mem]
  exact h.2.1 _ _ (union_subset_union Subset.rfl (filter_subset_filter _ hu)) hj

theorem joint_flags (h : ClosedMap C) (g : ClosedMap D) (s : Finset α) :
    flags (joint C D) s ⊆ flags C s ∩ flags D s := by
  intro j hj
  rw [flag_mem] at hj
  obtain ⟨a,b⟩ := mem_inter.mp hj
  exact mem_inter.mpr ⟨flag_comp h s j _ inter_subset_left a,
    flag_comp g s j _ inter_subset_right b⟩

theorem joint_mass (h : ClosedMap C) (g : ClosedMap D) :
    (∑ s : Finset α, wt (joint C D) s) = ((intersections C D).card : ℝ) := by
  simpa only [joint_rows h g, mul_one, sum_const, nsmul_eq_mul] using
    mass_identity (joint_closed h g) (fun _ => 1)

theorem overlap_le (h : ClosedMap C) (g : ClosedMap D) :
    overlap C D ≤ ((intersections C D).card : ℝ) := by
  rw [← joint_mass h g]
  exact sum_le_sum fun s _ => one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_le_card (joint_flags h g s)))

theorem overlap_exact (h : ClosedMap C) (g : ClosedMap D) (hc : HasCore C) (hd : HasCore D) :
    overlap C D = ((intersections C D).card : ℝ) := by
  rw [← joint_mass h g]
  refine sum_congr rfl fun s _ => ?_
  have he : flags (joint C D) s = flags C s ∩ flags D s := by
    apply Subset.antisymm (joint_flags h g s)
    intro j hj
    obtain ⟨a,b⟩ := mem_inter.mp hj
    exact mark_of_erased (joint_closed h g)
      (mem_inter.mpr ⟨(core_flag h hc s j).1 a, (core_flag g hd s j).1 b⟩)
  rw [wt, he]

theorem le_overlap (h : ClosedMap C) (g : ClosedMap D) :
    max ((rows C).card : ℝ) ((rows D).card : ℝ) ≤ overlap C D := by
  have base {A : Finset α → Finset α} (ha : ClosedMap A)
      (hf : ∀ s, flags C s ∩ flags D s ⊆ flags A s) :
      ((rows A).card : ℝ) ≤ overlap C D := by
    have hm : (∑ s : Finset α, wt A s) = ((rows A).card : ℝ) := by
      simpa only [mul_one, sum_const, nsmul_eq_mul] using mass_identity ha (fun _ => 1)
    rw [← hm]
    exact sum_le_sum fun s _ => one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_le_card (hf s)))
  exact max_le (base h fun _ => inter_subset_left) (base g fun _ => inter_subset_right)

/-- A single shared flag requiring two distinct positions. -/
theorem overlap_two (a b c : α) (hab : a ≠ b)
    (hp : ∀ s, flags C s ∩ flags D s = if a ∈ s ∧ b ∈ s then {c} else ∅) :
    8 * overlap C D = 7 * (2 : ℝ) ^ Fintype.card α := by
  let f (s : Finset α) : ℝ := 1 / 2 ^ (flags C s ∩ flags D s).card
  let V := (univ.erase a).erase b
  have hb : b ∈ (univ.erase a) := mem_erase.mpr ⟨hab.symm,mem_univ _⟩
  have hs : insert b V = univ.erase a := insert_erase hb
  have ha : insert a (insert b V) = univ := by rw [hs, insert_erase (mem_univ a)]
  have eq := law_split (insert b V) (show a ∉ insert b V by rw [hs]; simp) f
  rw [ha, powerset_univ, law_split V (notMem_erase b _) (fun s => f s + f (insert a s))] at eq
  have hc : Fintype.card α = V.card + 1 + 1 := by
    rw [show V.card + 1 = (univ.erase a).card from card_erase_add_one hb,
      card_erase_add_one (mem_univ a), card_univ]
  change 8 * (∑ s : Finset α, f s) = _
  rw [eq, mul_sum, hc, pow_succ, pow_succ]
  have ht : (∑ _s ∈ V.powerset, (7 : ℝ) * 2 * 2) = 7 * 2 ^ V.card * 2 * 2 := by
    rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [← mul_assoc, ← mul_assoc, ← ht]
  refine sum_congr rfl fun s hmem => ?_
  obtain ⟨hsub,hb'⟩ := subset_erase.mp (mem_powerset.mp hmem)
  have ha' := (subset_erase.mp hsub).2
  norm_num [f, hp, ha', hb', hab, hab.symm]

end
end Trigger
