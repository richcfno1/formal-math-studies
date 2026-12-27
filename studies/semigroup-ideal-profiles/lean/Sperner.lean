import Slices

namespace IdealWidth
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {i j : ι} {k : Vec ι} {A : Finset (Vec ι)}

theorem sperner (ha : A ⊆ cube k) (hf : Free A) : A.card ≤ centre k := by
  induction hn : dims k using Nat.strong_induction_on generalizing k A with
  | ind n ih =>
    by_cases hp : ∃ i j, i ≠ j ∧ 0 < k i ∧ 0 < k j
    · obtain ⟨i,j,h,hi,hj⟩ := hp
      rw [sum_bands ha i j,centre_rec k h]
      apply sum_le_sum
      intro c _
      rw [← folded_card h ha]
      exact ih _ (hn ▸ fewer h hi hj c) (folded_sub ha i j c) (folded_free h ha hf c) rfl
    · refine le_trans (b := 1) (card_le_one.mpr ?_) (centre_pos k)
      intro x hx y hy
      by_cases he : x ≤ y
      · exact hf _ hx _ hy he
      have he' : ¬ y ≤ x := fun h => he ((hf _ hy _ hx h).symm.le)
      obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, x i ≤ y i from he)
      obtain ⟨j,hj⟩ := not_forall.mp (show ¬∀ j, y j ≤ x j from he')
      have h₁ : x i ≤ k i := (cube_iff.mp (ha hx)) i
      have h₂ : y j ≤ k j := (cube_iff.mp (ha hy)) j
      exact (hp ⟨i,j,by rintro rfl; omega,by omega,by omega⟩).elim

theorem strict_band (ha : A ⊆ cube k) (hf : Free A) (h : i ≠ j)
    (hr : k i ≤ k j)
    (hs : (band k i j (k i) A).card < centre (fuse k i j (k i))) : A.card < centre k := by
  rw [sum_bands ha i j,centre_rec k h]
  apply sum_lt_sum
  · intro c _
    rw [← folded_card h ha]
    exact sperner (folded_sub ha i j c) (folded_free h ha hf c)
  · exact ⟨k i,by simp [hr],hs⟩

theorem zero_middle {i : ι} (hz : k i = 0) {x : Vec ι} (hx : x ∈ layer k (wt k/2)) :
    x i = 0 := Nat.eq_zero_of_le_zero (hz ▸ (layer_iff.mp hx).1 i)

theorem unit_strict (hi : k i = 1) (ht : 2 ≤ wt k) :
    centre (Function.update k i 0) < centre k := by
  let b := Function.update k i 0
  let r := wt k/2
  have hb : wt b + 1 = wt k := by
    have := wt_update k i 0
    unfold b
    omega
  have hz : b i = 0 := by simp [b]
  have ha : b ≤ k := by
    intro j
    by_cases he : j = i
    · subst j
      simp [hz]
    · simp [b,he]
  by_cases hp : wt b/2 = r
  · have hs : layer b (wt b/2) ⊆ layer k r := by
      intro x hx
      obtain ⟨hx',he⟩ := layer_iff.mp hx
      exact layer_iff.mpr ⟨hx'.trans ha,he.trans hp⟩
    obtain ⟨y,hy⟩ := layer_exists (r := r-1) b (by unfold r; omega)
    have hy' := (layer_iff.mp hy).1
    have hv : y i ≤ b i := hy' i
    have ht' : Function.update y i 1 ∈ layer k r := by
      refine layer_iff.mpr ⟨?_,?_⟩
      · intro j
        by_cases he : j = i
        · subst j
          simp [hi]
        · rw [Function.update_of_ne he]
          exact (hy'.trans ha) _
      · have := wt_update y i 1
        have := (layer_iff.mp hy).2
        unfold r at *
        omega
    apply card_lt_card (s := layer b (wt b/2)) (t := layer k r)
    exact ⟨hs,fun h => by have := zero_middle hz (h ht'); simp at this⟩
  · let f (x : Vec ι) := Function.update x i 1
    have hstep : wt b/2+1 = r := by unfold r at *; omega
    have hs : (layer b (wt b/2)).image f ⊆ layer k r := by
      intro z hz'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
      have hxi := zero_middle hz hx
      obtain ⟨hx',he⟩ := layer_iff.mp hx
      refine layer_iff.mpr ⟨?_,?_⟩
      · intro j
        by_cases h : j = i
        · subst j
          simp [f,hi]
        · simpa [f,h] using (hx'.trans ha) j
      · have := wt_update x i 1
        unfold f
        omega
    have hin : Set.InjOn f ↑(layer b (wt b/2)) := by
      intro x hx y hy h
      funext j
      by_cases he : j = i
      · subst j
        rw [zero_middle hz hx,zero_middle hz hy]
      · simpa [f,he] using congrFun h j
    obtain ⟨y,hy⟩ := layer_exists (r := r) b (by unfold r; omega)
    have hy' := (layer_iff.mp hy).1
    have hv : y i ≤ b i := hy' i
    change (layer b (wt b/2)).card < (layer k r).card
    rw [← card_image_iff.mpr hin]
    refine card_lt_card ⟨hs,?_⟩
    intro h
    obtain ⟨x,_,he⟩ := mem_image.mp (h (layer_iff.mpr ⟨hy'.trans ha,(layer_iff.mp hy).2⟩))
    rw [← he] at hv
    simp [f,hz] at hv

end IdealWidth
