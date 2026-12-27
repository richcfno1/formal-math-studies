import Realization

namespace IdealWidth
open Finset

variable {d h : ℕ} {i j u : Fin d} {S I : Set ℕ} {A : Family}

/-- An increase in the coordinates of S forces a missing edge in
the ideal box. The source column is the difference of the two residues. -/
theorem forbidden (hs : Numerical d S) (hi : Normal S I)
    (he : u.val+1+i.val = j.val) (hb : coords d S i < coords d S j)
    (hx : coords d I u = 0) : coords d I j ≠ coords d S j := by
  have ht := closed hs hi
  have hu := at_coord ht u
  rw [hx,code,mul_zero,zero_add] at hu
  have hm := hi.2 _ hu _ (at_coord (closed hs (self_normal hs)) i)
  have ha : u.val+1+code i (coords d S i) = code j (coords d S i) := by
    unfold code
    omega
  rw [ha,mem_code ht] at hm
  omega

theorem room (k : Vec (Fin d)) (hk : ∀ i, 0 < k i) (hn : 3 ≤ d+h) (u j : Fin d)
    (hu : u ≠ j) : k u + k j < wt (liftVec h k) := by
  let b := put k u j 0 0
  have ht : wt b + k u + k j = wt k := by simpa [b] using wt_put hu k 0 0
  rw [lift_weight]
  by_cases hh : 0 < h
  · omega
  have hcard : ({u,j} : Finset (Fin d)).card < (univ : Finset (Fin d)).card := by
    rw [card_pair hu,card_univ,Fintype.card_fin]
    omega
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card hcard
  simp only [mem_insert,mem_singleton,not_or] at hw
  have hl := coord_le_sum b w
  have hy : b w = k w := put_other hw.1 hw.2 _ _ _
  have := hk w
  omega

theorem inversion_strict (hs : Numerical d S) (ha : Admissible S h A)
    (hk : Flat (coords d S)) (hn : 3 ≤ d+h) (hj : i < j) (hb : coords d S i < coords d S j) :
    A.card < profile h (coords d S) := by
  let u : Fin d := ⟨j.val-i.val-1,by omega⟩
  have hd : u.val+1+i.val = j.val := by simp only [u]; omega
  have hu : u ≠ j := by intro e; rw [e] at hd; omega
  obtain ⟨t,ht⟩ := tagging.mp ha.2
  obtain ⟨he,hsu,hf⟩ := lift_family hs ha.1 ht
  rw [← he]
  have hle : coords d S u ≤ coords d S j := by have := hk i u; omega
  apply omit_edge hsu hf (show some u ≠ some j by simpa) hle (hk u j)
    (Or.inr (room _ (positive_coords hs) hn u j hu))
  intro z hz
  obtain ⟨I,hi,rfl⟩ := mem_image.mp hz
  exact forbidden hs (ha.1 I hi) hd hb

theorem sharp_shape (hs : Numerical d S) (ha : Admissible S h A)
    (hk : Flat (coords d S)) (hn : 3 ≤ d+h)
    (he : profile h (coords d S) ≤ A.card) : Antitone (coords d S) := by
  intro i j hij
  by_contra! hb
  have ht : i < j := lt_of_le_of_ne hij (by rintro rfl; omega)
  exact (inversion_strict hs ha hk hn ht hb).not_ge he

end IdealWidth
