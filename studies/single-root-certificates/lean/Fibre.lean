import Cells

/-! # Comparing the numbers of generators across an edge -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] [Fintype α] {C : Finset α → Finset α}

omit [Fintype α] in
theorem cl_insert (h : ClosedMap C) (i : α) (s : Finset α) :
    C (insert i (C s)) = C (insert i s) := by
  refine Subset.antisymm ?_ (h.2.1 _ _ (insert_subset_insert i (h.1 s)))
  have hs : insert i (C s) ⊆ C (insert i s) :=
    insert_subset (h.1 _ (mem_insert_self _ _)) (h.2.1 _ _ (subset_insert _ _))
  simpa only [h.2.2] using h.2.1 _ _ hs

omit [LinearOrder α] [Fintype α] in
theorem cl_mid (h : ClosedMap C) {s t x : Finset α}
    (he : C s = x) (hs : s ⊆ t) (ht : t ⊆ x) : C t = x := by
  subst x
  exact Subset.antisymm (by simpa only [h.2.2] using h.2.1 _ _ ht) (h.2.1 _ _ hs)

theorem cell_mono (h : ClosedMap C) {s t : Finset α} (hs : s ⊆ t) :
    (cell C (C s)).card ≤ (cell C (C t)).card := by
  let B := C t \ C s
  have he {u : Finset α} (hu : u ∈ cell C (C s)) : u ⊆ C s := by
    rw [← (cell_mem _ _ _).1 hu]
    exact h.1 u
  have recover {u : Finset α} (hu : u ∈ cell C (C s)) : (u ∪ B) ∩ C s = u := by
    ext i
    simp only [B, mem_inter, mem_union, mem_sdiff]
    exact ⟨fun hh => hh.1.resolve_right (fun z => z.2 hh.2), fun m => ⟨Or.inl m,he hu m⟩⟩
  refine card_le_card_of_injOn (fun u => u ∪ B) ?_ ?_
  · intro u hu
    change u ∈ cell C (C s) at hu
    change u ∪ B ∈ cell C (C t)
    rw [cell_mem]
    have h₀ : C (u ∪ B) ⊆ C t := by
      have hz : u ∪ B ⊆ C t :=
        union_subset ((he hu).trans (h.2.1 _ _ hs)) sdiff_subset
      simpa only [h.2.2] using h.2.1 _ _ hz
    refine Subset.antisymm h₀ ?_
    intro j hj
    by_cases hm : j ∈ C s
    · exact h.2.1 u _ subset_union_left (by rwa [(cell_mem _ _ _).mp hu])
    · exact h.1 _ (mem_union_right u (mem_sdiff.mpr ⟨hj,hm⟩))
  · intro u hu v hv eq
    exact (recover hu).symm.trans ((congrArg (fun z => z ∩ C s) eq).trans (recover hv))

theorem density_decr (h : ClosedMap C) {a : Finset α → ℝ} (ha : Decr a) :
    Decr (density C a) := by
  refine ⟨fun s => div_nonneg (ha.1 _) (cell_pos _ _).le, fun s t hs =>
    le_trans (div_le_div_of_nonneg_right (ha.2 _ _ (h.2.1 s t hs)) (cell_pos _ _).le)
      (div_le_div_of_nonneg_left (ha.1 _) (cell_pos C s) ?_)⟩
  exact_mod_cast cell_mono h hs

/-- Recover both arguments by intersecting with the old row and its complement. -/
theorem fresh_product (h : ClosedMap C) {y x : Finset α}
    (P : Finset (Finset α)) (hd : ∀ p ∈ P, Disjoint p y)
    (hp : ∀ p ∈ P, C (y ∪ p) = x) :
    P.card * (cell C y).card ≤ (cell C x).card := by
  have sub {u : Finset α} (hu : u ∈ cell C y) : u ⊆ y := by
    rw [← (cell_mem _ _ _).mp hu]
    exact h.1 u
  rw [← card_product]
  refine card_le_card_of_injOn (fun z => z.2 ∪ z.1) ?_ ?_
  · rintro ⟨p,u⟩ hz
    obtain ⟨hP,hu⟩ := mem_product.mp hz
    apply (cell_mem C x _).2
    have e : y ⊆ C (u ∪ p) := by
      rw [← (cell_mem _ _ _).mp hu]
      exact h.2.1 _ _ subset_union_left
    have f := cl_mid h (s := u ∪ p) (t := y ∪ p) rfl
      (union_subset_union (sub hu) Subset.rfl)
      (union_subset e (subset_union_right.trans (h.1 _)))
    exact f.symm.trans (hp p hP)
  · rintro ⟨p,u⟩ hz ⟨q,v⟩ hz' e
    obtain ⟨hp,hu⟩ := mem_product.mp hz
    obtain ⟨hq,hv⟩ := mem_product.mp hz'
    change u ∪ p = v ∪ q at e
    have hy {w z : Finset α} (hw : w ⊆ y) (hz : Disjoint z y) :
        (w ∪ z) ∩ y = w := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hw, disjoint_iff_inter_eq_empty.mp hz,
        union_empty]
    have eq := (hy (sub hu) (hd _ hp)).symm.trans
      ((congrArg (fun z => z ∩ y) e).trans (hy (sub hv) (hd _ hq)))
    subst v
    have dp := (hd _ hp).mono_right (sub hu)
    have dq := (hd _ hq).mono_right (sub hu)
    have eq' := congrArg (fun z => z \ u) e
    simp only [union_sdiff_left, sdiff_eq_self_of_disjoint dp,
      sdiff_eq_self_of_disjoint dq] at eq'
    exact Prod.ext eq' rfl

theorem twice_gain (k : ℕ) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    cases k with
    | zero => decide
    | succ m => omega

/-- Besides all choices containing i there is one extra choice when
removing i from the resulting closure leaves a nonclosed set. -/
theorem cell_increase (h : ClosedMap C) (s : Finset α) (i : α) (hi : i ∉ C s) :
    (2 * (gain C s i).card +
      if C ((C (insert i s)).erase i) = (C (insert i s)).erase i then 0 else 1) *
        (cell C (C s)).card ≤ (cell C (C (insert i s))).card := by
  let x := C (insert i s)
  let y := C s
  let D := gain C s i
  let Q := D.powerset.image (insert i)
  have hy : y ⊆ x := h.2.1 _ _ (subset_insert i s)
  have hx : i ∈ x := h.1 _ (mem_insert_self i s)
  have he : C x = x := h.2.2 _
  have hd : i ∉ D := fun a => (mem_sdiff.mp a).2 (mem_insert_self i y)
  have du : Disjoint D y :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_insert_of_mem b)
  have hq : D ∉ Q := by
    intro e
    obtain ⟨t,_,eq⟩ := mem_image.mp e
    exact hd (eq ▸ mem_insert_self i t)
  have cq : Q.card = 2 ^ D.card := by
    rw [show Q = _ from rfl, card_image_of_injOn, card_powerset]
    intro u hu v hv huv
    have e := congrArg (fun z => z.erase i) huv
    simpa only [erase_insert (notMem_mono (mem_powerset.mp hu) hd),
      erase_insert (notMem_mono (mem_powerset.mp hv) hd)] using e
  have sq (p : Finset α) (hp : p ∈ Q) : Disjoint p y ∧ C (y ∪ p) = x := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    have hu' := mem_powerset.mp hu
    refine ⟨disjoint_insert_left.mpr ⟨hi,du.mono_left hu'⟩, ?_⟩
    apply cl_mid h (show C (insert i y) = x from cl_insert h i s)
    · exact insert_subset (mem_union_right _ (mem_insert_self _ _)) subset_union_left
    · exact union_subset hy (insert_subset hx (hu'.trans sdiff_subset))
  rw [show gain C s i = D from rfl]
  by_cases e : C (x.erase i) = x.erase i
  · rw [ite_eq_left e, Nat.add_zero]
    refine le_trans (Nat.mul_le_mul_right _ (show 2 * D.card ≤ Q.card by rw [cq]; exact twice_gain _)) ?_
    exact fresh_product h Q (fun p hp => (sq p hp).1) (fun p hp => (sq p hp).2)
  rw [ite_eq_right e]
  have he' : C (y ∪ D) = x := by
    have eq : y ∪ D = x.erase i := by
      ext j
      change j ∈ y ∪ (x \ insert i y) ↔ _
      simp only [mem_union, mem_sdiff, mem_insert, mem_erase]
      grind
    rw [eq]
    have hu : C (x.erase i) ⊆ x := by simpa only [he] using h.2.1 _ _ (erase_subset i x)
    have hj : i ∈ C (x.erase i) := by
      by_contra no
      exact e (Subset.antisymm (subset_erase.mpr ⟨hu,no⟩) (h.1 _))
    exact Subset.antisymm hu (by simpa only [insert_erase hx] using insert_subset hj (h.1 (x.erase i)))
  have cle : 2 * D.card + 1 ≤ (insert D Q).card := by
    rw [card_insert_of_notMem hq,cq]
    exact Nat.add_le_add_right (twice_gain _) _
  refine le_trans (Nat.mul_le_mul_right _ cle) ?_
  apply fresh_product h
  · intro p hp
    rcases mem_insert.mp hp with rfl|hq'
    · exact du
    · exact (sq p hq').1
  · intro p hp
    rcases mem_insert.mp hp with rfl|hq'
    · exact he'
    · exact (sq p hq').2

theorem local_density (h : ClosedMap C) {a : Finset α → ℝ} (ha : Decr a)
    (s : Finset α) (i : α) :
    2 * (density C a (insert i s) * (gain C s i).card) + density C a (insert i s) +
      (if i ∉ C s ∧ C (insert i (C s)) = insert i (C s) then density C a s else 0) ≤
      density C a s + (if C ((C (insert i s)).erase i) = (C (insert i s)).erase i
        then density C a (insert i s) else 0) := by
  by_cases hi : i ∈ C s
  · have he : C (insert i s) = C s :=
      cl_mid h rfl (subset_insert _ _) (insert_subset hi (h.1 s))
    have hg : gain C s i = ∅ := by simp [gain,he,hi]
    have hnn := (density_decr h ha).1 (insert i s)
    have hle := (density_decr h ha).2 _ _ (subset_insert i s)
    rw [ite_eq_right fun hz => hz.1 hi, hg]
    simp only [card_empty,Nat.cast_zero,mul_zero,zero_add,add_zero]
    split <;> linarith
  by_cases hh : C (insert i (C s)) = insert i (C s)
  · rw [cl_insert h] at hh
    have hg : gain C s i = ∅ := by simp [gain,hh]
    have hdel : C ((C (insert i s)).erase i) = (C (insert i s)).erase i := by
      rw [hh,erase_insert hi,h.2.2]
    rw [ite_eq_left hdel, ite_eq_left ⟨hi,(cl_insert h i s).trans hh⟩, hg]
    simp [add_comm]
  rw [ite_eq_right fun hz => hh hz.2]
  let b := if C ((C (insert i s)).erase i) = (C (insert i s)).erase i then (0:ℕ) else 1
  have hc : ((2 * (gain C s i).card + b : ℕ) : ℝ) * ((cell C (C s)).card : ℝ) ≤
      (cell C (C (insert i s))).card := by exact_mod_cast cell_increase h s i hi
  have hn := (density_decr h ha).1 (insert i s)
  have he : density C a (insert i s) * ((2 * (gain C s i).card + b : ℕ) : ℝ) ≤
      density C a s := by
    conv_rhs => unfold density
    rw [le_div_iff₀ (cell_pos C s), mul_assoc]
    refine (mul_le_mul_of_nonneg_left hc hn).trans ?_
    rw [density, div_mul_cancel₀ _ (cell_pos C _).ne']
    exact ha.2 _ _ (h.2.1 _ _ (subset_insert _ _))
  unfold b at he
  split_ifs at he ⊢ <;> push_cast at he <;> linarith

end
end Trigger
