import Cube
import RootDefs

/-! # Edge isoperimetry for upper families on finite Boolean cubes

The two sections of an upper family have nested supports. Their sizes
therefore determine the entire contribution of the edges between them.
We first prove the numerical inequality matching this decomposition.
-/

namespace Trigger
open Finset
noncomputable section

theorem edge_symm (n : ℕ) (x : ℝ) :
    profile n (2 ^ n - x) = profile n x := by
  cases n with
  | zero => simp [profile]
  | succ n => simp only [profile, sub_sub_cancel, min_comm]

theorem edge_lower {n : ℕ} {x : ℝ} (hx : x ≤ 2 ^ n) :
    profile (n + 1) x = x + profile n x := by
  rw [profile, min_eq_left (by rw [pow_succ]; linarith)]

theorem edge_upper {n : ℕ} {x : ℝ} (hx : 2 ^ n ≤ x) :
    profile (n + 1) x = (2 ^ (n + 1) - x) + profile n (2 ^ (n + 1) - x) := by
  rw [profile, min_eq_right (by rw [pow_succ]; linarith)]

/-- The stronger size inequality is needed only for integer arguments. -/
def edgeSubadd (n : ℕ) : Prop :=
  ∀ x y : ℕ, x + y ≤ 2 ^ n →
    profile n ((x : ℝ) + y) + 2 * min (x : ℝ) y ≤ profile n x + profile n y

theorem edge_split {n : ℕ} (ih : edgeSubadd n) {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ 2 ^ n) :
    profile (n + 1) ((x : ℝ) + y) ≤ profile n x + profile n y + (y - (x : ℝ)) := by
  have hl : (x : ℝ) ≤ y := by exact_mod_cast hxy
  by_cases h : x + y ≤ 2 ^ n
  · have hp := ih x y h
    rw [min_eq_left hl] at hp
    rw [edge_lower (by exact_mod_cast h : (x : ℝ) + y ≤ 2 ^ n)]
    linarith
  · have hx : x ≤ 2 ^ n := hxy.trans hy
    have hp := ih (2 ^ n - y) (2 ^ n - x) (by omega)
    have hle : ((2 ^ n - y : ℕ) : ℝ) ≤ ((2 ^ n - x : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_left hxy (2 ^ n)
    rw [min_eq_left hle, Nat.cast_sub hy, Nat.cast_sub hx] at hp
    push_cast at hp
    rw [edge_symm, edge_symm] at hp
    have hh : 2 ^ n ≤ (x : ℝ) + y := by exact_mod_cast le_of_not_ge h
    rw [edge_upper hh, pow_succ]
    rw [show (2 : ℝ)^n * 2 - (x + y) = (2 ^ n - y) + (2 ^ n - x) by ring]
    linarith

theorem edge_subadd_step {n : ℕ} (ih : edgeSubadd n)
    {x y : ℕ} (hxy : x ≤ y) (hs : x + y ≤ 2 ^ (n + 1)) :
    profile (n + 1) ((x : ℝ) + y) + 2 * min (x : ℝ) y ≤
      profile (n + 1) x + profile (n + 1) y := by
  rw [pow_succ] at hs
  have hx : x ≤ 2 ^ n := by omega
  have hl : (x : ℝ) ≤ y := by exact_mod_cast hxy
  rw [min_eq_left hl, edge_lower (by exact_mod_cast hx : (x : ℝ) ≤ 2 ^ n)]
  by_cases hy : y ≤ 2 ^ n
  · rw [edge_lower (by exact_mod_cast hy : (y : ℝ) ≤ 2 ^ n)]
    linarith only [edge_split ih hxy hy]
  · have hy' : 2 ^ n ≤ y := by omega
    have ha : 2 ^ n ≤ (y : ℝ) := by exact_mod_cast hy'
    have hb : 2 ^ n ≤ (x : ℝ) + y := by linarith [Nat.cast_nonneg (α := ℝ) x]
    rw [edge_upper hb, edge_upper ha, pow_succ]
    have hp := ih x (y - 2 ^ n) (by omega)
    have hn : (0 : ℝ) ≤ min (x : ℝ) ((y - 2 ^ n : ℕ) : ℝ) :=
      le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [Nat.cast_sub hy'] at hp hn
    push_cast at hp hn
    have h₁ := edge_symm n ((x : ℝ) + (y - 2 ^ n))
    have h₂ := edge_symm n ((y : ℝ) - 2 ^ n)
    rw [show (2 : ℝ)^n - (x + (y - 2 ^ n)) = 2 ^ n * 2 - (x + y) by ring] at h₁
    rw [show (2 : ℝ)^n - (y - 2 ^ n) = 2 ^ n * 2 - y by ring] at h₂
    linarith only [hp, hn, h₁, h₂]

theorem edge_subadd (n : ℕ) : edgeSubadd n := by
  induction n with
  | zero =>
    intro x y h
    rw [pow_zero] at h
    have hm : x = 0 ∨ y = 0 := by omega
    rcases hm with rfl | rfl <;> simp [profile]
  | succ n ih =>
    intro x y h
    rcases le_total x y with hxy | hyx
    · exact edge_subadd_step ih hxy h
    · rw [add_comm (x : ℝ), min_comm, add_comm (profile (n + 1) x)]
      exact edge_subadd_step ih hyx (by rw [add_comm]; exact h)

variable {α : Type} [LinearOrder α]

/-- The lower section contributes one negative unit per member and the
upper section contributes one positive unit per member. -/
theorem edge_mass {V : Finset α} {i : α} (hi : i ∉ V)
    {A B : Finset (Finset α)} (ha : A ⊆ V.powerset) (hb : B ⊆ V.powerset) :
    (A ∪ B.image (insert i)).card = A.card + B.card ∧
    mass (insert i V) (A ∪ B.image (insert i)) =
      mass V A + mass V B + (B.card - (A.card : ℝ)) := by
  have hdis : Disjoint A (B.image (insert i)) := by
    refine disjoint_left.mpr fun s hs ht => ?_
    obtain ⟨t, _, rfl⟩ := mem_image.mp ht
    exact hi (mem_powerset.mp (ha hs) (mem_insert_self i t))
  have hinj : Set.InjOn (fun s : Finset α => insert i s) ↑B := by
    intro s hs t ht h
    have h' := congrArg (fun a : Finset α => a.erase i) h
    simpa only [erase_insert (notMem_mono (mem_powerset.mp (hb hs)) hi),
      erase_insert (notMem_mono (mem_powerset.mp (hb ht)) hi)] using h'
  constructor
  · rw [card_union_of_disjoint hdis, card_image_of_injOn hinj]
  have h₀ : (∑ s ∈ A, (2 * (s.card : ℝ) - ((insert i V).card : ℝ))) =
      mass V A - A.card := by
    calc
      _ = ∑ s ∈ A, (2 * (s.card : ℝ) - (V.card : ℝ) - 1) := by
        refine sum_congr rfl fun s _ => ?_
        rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by simp [mass, sum_sub_distrib]
  have h₁ : (∑ s ∈ B, (2 * ((insert i s).card : ℝ) - ((insert i V).card : ℝ))) =
      mass V B + B.card := by
    calc
      _ = ∑ s ∈ B, (2 * (s.card : ℝ) - (V.card : ℝ) + 1) := by
        refine sum_congr rfl fun s hs => ?_
        rw [card_insert_of_notMem hi,
          card_insert_of_notMem (notMem_mono (mem_powerset.mp (hb hs)) hi)]
        push_cast
        ring
      _ = _ := by simp [mass, sum_add_distrib]
  rw [mass, sum_union hdis, sum_image hinj, h₀, h₁]
  ring

/-- The profile bounds the number of edges leaving an upper family. -/
theorem cube_edge (V : Finset α) (A : Finset (Finset α))
    (ha : A ⊆ V.powerset) (hu : upperOn V A) :
    profile V.card A.card ≤ mass V A := by
  induction V using Finset.induction_on generalizing A with
  | empty =>
    have hz : ∀ s ∈ A, s = ∅ := fun _ h => subset_empty.mp (mem_powerset.mp (ha h))
    rw [mass, card_empty, profile]
    exact sum_nonneg fun s h => by simp [hz s h]
  | insert i V hi ih =>
    let B := V.powerset.filter fun s => s ∈ A
    let D := V.powerset.filter fun s => insert i s ∈ A
    have hb : B ⊆ V.powerset := filter_subset _ _
    have hd : D ⊆ V.powerset := filter_subset _ _
    have hbu : upperOn V B := by
      intro s hs t ht hst
      exact mem_filter.mpr ⟨ht, hu _ (mem_filter.mp hs).2 _
        (mem_powerset.mpr ((mem_powerset.mp ht).trans (subset_insert i V))) hst⟩
    have hdu : upperOn V D := by
      intro s hs t ht hst
      exact mem_filter.mpr ⟨ht, hu _ (mem_filter.mp hs).2 _
        (mem_powerset.mpr (insert_subset_insert i (mem_powerset.mp ht)))
        (insert_subset_insert i hst)⟩
    have hbd : B ⊆ D := by
      intro s hs
      obtain ⟨hv, h⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hv, hu _ h _ (mem_powerset.mpr
        (insert_subset_insert i (mem_powerset.mp hv))) (subset_insert i s)⟩
    have hA : A = B ∪ D.image (insert i) := by
      ext s
      rw [mem_union]
      constructor
      · intro hs
        have he := subset_insert_iff.mp (mem_powerset.mp (ha hs))
        by_cases his : i ∈ s
        · exact .inr (mem_image.mpr ⟨s.erase i, mem_filter.mpr
            ⟨mem_powerset.mpr he, by rwa [insert_erase his]⟩, insert_erase his⟩)
        · rw [erase_eq_of_notMem his] at he
          exact .inl (mem_filter.mpr ⟨mem_powerset.mpr he, hs⟩)
      · rintro (hs | hs)
        · exact (mem_filter.mp hs).2
        · obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
          exact (mem_filter.mp ht).2
    have hdcard : D.card ≤ 2 ^ V.card := by
      simpa only [card_powerset] using card_le_card hd
    obtain ⟨hc, hm⟩ := edge_mass hi hb hd
    rw [hA, card_insert_of_notMem hi, hc, Nat.cast_add, hm]
    exact (edge_split (edge_subadd V.card) (card_le_card hbd) hdcard).trans
      (add_le_add (add_le_add (ih B hb hbu) (ih D hd hdu)) le_rfl)

end
end Trigger
