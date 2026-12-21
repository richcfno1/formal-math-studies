import Cost
import Approx

/-! # The best rectangular approximation loses more than one whole section -/
namespace Rectangle
open Finset

variable {α : Type} [LinearOrder α]
variable {P Q : Finset (Finset α)} {w : Finset α → ℕ} {M N : ℕ}

/-- For a closed candidate, extend or shrink it to get the wrong parity. -/
theorem closed_strict (h : Table P w M N) (hq : Q ⊆ P) (hn : Q.Nonempty)
    (hc : UC Q) : (N : ℤ) < loss w M N Q := by
  by_contra! hl
  have hcap := h.cap
  obtain ⟨hb, ho⟩ := closed_loss h hq hn hc (by omega)
  rw [Nat.even_iff] at ho
  by_cases he : Q = P
  · subst Q
    obtain ⟨z,hz,hw,hu⟩ := some_partial h hb
    have hs := h.many
    have hk := card_erase_of_mem hz
    have hl' : loss w M N (P.erase z) < 2 * (N : ℤ) := by
      rw [loss_erase hz]
      omega
    have he' := (closed_loss h (erase_subset z P) (card_pos.mp (by omega)) hu hl').2
    rw [Nat.even_iff] at he'
    omega
  obtain ⟨z,hz,hnz,hu⟩ := extend_one h.closed hq hc he
  have hw := (h.sizes z hz).1
  have hl' : loss w M N (insert z Q) < 2 * (N : ℤ) := by
    rw [loss_insert hnz]
    omega
  have he' := (closed_loss h (insert_subset hz hq) (insert_nonempty z Q) hu hl').2
  rw [Nat.even_iff, card_insert_of_notMem hnz] at he'
  omega

/-- If a union is missing at this cost, it is the only omitted row.
All retained rows other than the two witnesses must have full weight. -/
theorem exceptional (h : Table P w M N) (hq : Q ⊆ P) (hl : loss w M N Q ≤ N)
    {x y : Finset α} (hx : x ∈ Q) (hy : y ∈ Q) (hz : x ∪ y ∉ Q) :
    P = insert (x ∪ y) Q ∧ (∀ t ∈ Q, t ≠ x → t ≠ y → N ≤ w t) := by
  have hxy : x ≠ y := by
    rintro rfl
    exact hz (by simpa only [union_self])
  have hsub : ({x,y} : Finset _) ⊆ Q := insert_subset hx (singleton_subset_iff.mpr hy)
  have hzp := h.closed _ (hq hx) _ (hq hy)
  have hzu := mem_sdiff.mpr ⟨hzp,hz⟩
  have hm := h.merge _ (hq hx) _ (hq hy)
  constructor
  · apply Subset.antisymm _ (insert_subset hzp hq)
    intro t ht
    by_contra he
    obtain ⟨htz,htq⟩ := not_or.mp (mt mem_insert.mpr he)
    have hb := budget h hq hl hsub
      (insert_subset (mem_sdiff.mpr ⟨ht,htq⟩) (singleton_subset_iff.mpr hzu))
    rw [sum_pair hxy, sum_pair htz] at hb
    have := (h.sizes t ht).1
    omega
  · intro t ht htx hty
    have hb := budget h hq hl (insert_subset ht hsub) (singleton_subset_iff.mpr hzu)
    have ht' : t ∉ ({x,y} : Finset _) := by simp [htx,hty]
    rw [sum_insert ht', sum_pair hxy, sum_singleton] at hb
    omega

/-- Closing the candidate and then removing one witness gives two consecutive
cardinalities at cost strictly below two capacities. -/
theorem missing_union (h : Table P w M N) (hq : Q ⊆ P) {x y : Finset α}
    (hx : x ∈ Q) (hy : y ∈ Q) (hz : x ∪ y ∉ Q)
    (hyw : N < 2 * w y) (hzw : 2 * w (x ∪ y) ≤ N) :
    (N : ℤ) < loss w M N Q := by
  by_contra! hl
  obtain ⟨he, hfull⟩ := exceptional h hq hl hx hy hz
  have hxp := hq hx
  have hzp := h.closed _ hxp _ (hq hy)
  have hw := (h.sizes _ hzp).1
  have hm := h.merge _ hxp _ (hq hy)
  have hk := h.many
  have hp : loss w M N P = loss w M N Q + N - 2 * (w (x ∪ y) : ℤ) := by
    rw [he, loss_insert hz]
  have ho := (closed_loss h (Subset.refl P) (card_pos.mp (by omega)) h.closed (by omega)).2
  have hn : ¬ y ⊆ x := fun hs => hz ((union_eq_left.mpr hs).symm ▸ hx)
  have hu : UC (P.erase x) := by
    apply remove_partial h (by omega)
    intro t ht htx
    obtain ⟨hs,hte⟩ := Finset.ssubset_iff_subset_ne.mp htx
    have htq : t ∈ Q := by
      rw [he] at ht
      rcases mem_insert.mp ht with rfl | h'
      · exact False.elim (hn (union_subset_right hs))
      exact h'
    exact hfull _ htq hte (fun e => hn (e ▸ hs))
  have hd := card_erase_of_mem hxp
  have hl' : loss w M N (P.erase x) < 2 * (N : ℤ) := by
    rw [loss_erase hxp]
    omega
  have ho' := (closed_loss h (erase_subset _ _) (card_pos.mp (by omega)) hu hl').2
  rw [Nat.even_iff] at ho ho'
  omega

theorem heavy_strict (h : Table P w M N) (hm : N < M) :
    (N : ℤ) < loss w M N (heavy P w N) := by
  have hq : heavy P w N ⊆ P := filter_subset _ _
  by_cases hn : (heavy P w N).Nonempty
  · by_cases hc : UC (heavy P w N)
    · exact closed_strict h hq hn hc
    unfold UC at hc
    push Not at hc
    obtain ⟨x,hx,y,hy,hz⟩ := hc
    exact missing_union h hq hx hy hz (mem_filter.mp hy).2
      (le_of_not_gt fun hw => hz (mem_filter.mpr ⟨h.closed _ (hq hx) _ (hq hy), hw⟩))
  rw [not_nonempty_iff_eq_empty.mp hn]
  simpa [loss] using hm

/-- The candidate Q can be arbitrary, with no closure requirement. -/
theorem table_strict (h : Table P w M N) (hm : N < M) (hq : Q ⊆ P) :
    (N : ℤ) < loss w M N Q :=
  (heavy_strict h hm).trans_le (heavy_min h hq)

/-- If no row has more than half the tags, every nonempty choice costs
at least as much as one of its singletons. -/
theorem nonempty_strict (h : Table P w M N) (hq : Q ⊆ P) (hn : Q.Nonempty) :
    (N : ℤ) < loss w M N Q := by
  by_cases hh : (heavy P w N).Nonempty
  · have hd : N < M := by
      obtain ⟨x,hx⟩ := hh
      obtain ⟨hx',hw⟩ := mem_filter.mp hx
      have hne : x ≠ ∅ := by
        rintro rfl
        exact h.noempty hx'
      obtain ⟨i,hi⟩ := nonempty_of_ne_empty hne
      have hs : ({x} : Finset _) ⊆ P.filter fun y => i ∈ y :=
        singleton_subset_iff.mpr (mem_filter.mpr ⟨hx',hi⟩)
      have he := sum_le_sum_of_subset (f := w) hs
      rw [sum_singleton] at he
      have hr := h.rare i
      omega
    exact table_strict h hd hq
  obtain ⟨x,hx⟩ := hn
  have hu : UC ({x} : Finset _) := by
    intro a ha b hb
    rw [mem_singleton.mp ha, mem_singleton.mp hb, union_self]
    exact mem_singleton_self _
  have he := closed_strict h (singleton_subset_iff.mpr (hq hx)) (singleton_nonempty x) hu
  have hb : 2 * (∑ t ∈ Q.erase x, w t) ≤ N * (Q.erase x).card := by
    rw [two_mul, ← sum_add_distrib, Nat.mul_comm N]
    apply le_trans _ (sum_const_nat (s := Q.erase x) (f := fun _ => N)
      (fun _ _ => rfl)).le
    apply sum_le_sum
    intro t ht
    have h' : ¬ N < 2 * w t := fun hl =>
      hh ⟨t,mem_filter.mpr ⟨hq (mem_erase.mp ht).2,hl⟩⟩
    omega
  have hi := loss_erase (w := w) (M := M) (N := N) hx
  unfold loss at he
  rw [card_singleton, sum_singleton, Nat.cast_one, mul_one] at he
  have hd : (M : ℤ) ≤ loss w M N (Q.erase x) := by
    unfold loss
    rw [← Nat.cast_mul]
    omega
  omega

end Rectangle
