import Sperner

namespace IdealWidth
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {i j : ι} {k : Vec ι} {A : Finset (Vec ι)}

/-- Deleting one extreme pair of coordinates costs at least one
place in a maximum antichain, with a precise two-column exception. -/
theorem omit_edge (ha : A ⊆ cube k) (hf : Free A) (h : i ≠ j)
    (hr : k i ≤ k j) (hd : k j ≤ k i+1) (ht : k i = k j ∨ k i + k j < wt k)
    (hm : ∀ x ∈ A, x i = 0 → x j ≠ k j) : A.card < centre k := by
  apply strict_band ha hf h hr
  have hlast (x : Vec ι) (hx : x ∈ band k i j (k i) A) : x i = 0 ∧ x j = k i ∧ k i < k j := by
    obtain ⟨hx',he⟩ := band_mem.mp hx
    have hi : x i ≤ k i := (cube_iff.mp (ha hx')) i
    have hj : x j ≤ k j := (cube_iff.mp (ha hx')) j
    unfold label at he
    have hz : x i = 0 := by omega
    have := hm x hx' hz
    omega
  by_cases he : k i = k j
  · have hz : band k i j (k i) A = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun x hx => (hlast x hx).2.2.ne he)
    rw [hz,card_empty]
    exact centre_pos _
  · let b := fuse k i j (k i)
    have hj : b j = 1 := by rw [show b = fuse k i j (k i) from rfl,fuse,put_right]; omega
    have hb : 2 ≤ wt b := by
      have := wt_fuse (k := k) (c := k i) h (by omega)
      unfold b
      omega
    have hs : folded k i j (k i) A ⊆ cube (Function.update b j 0) := by
      intro z hz
      have hl : z ≤ b := cube_iff.mp (folded_sub ha i j (k i) hz)
      apply cube_iff.mpr
      intro u
      by_cases hu : u = j
      · subst u
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        obtain ⟨hx₁,hx₂,_⟩ := hlast x hx
        rw [pack,put_right,hx₁,hx₂,Function.update_self]
        simp
      · rw [Function.update_of_ne hu]
        exact hl u
    rw [← folded_card h ha]
    exact (sperner hs (folded_free h ha hf _)).trans_lt (unit_strict hj hb)

def level (k : Vec ι) (i j : ι) := put k i j (k i+1) (k j-1)

omit [Fintype ι] in
theorem level_caps (h : i ≠ j) (hj : k i < k j) (c : ℕ) :
    fuse (level k i j) i j c = fuse k i j c := by
  unfold level fuse
  rw [put_left h,put_right,show k i+1+(k j-1)=k i+k j by omega]
  simp [put,Function.update_comm h]

theorem level_centre (h : i ≠ j) (hj : k i < k j) :
    centre (level k i j) = centre k +
      if k i + 1 < k j then centre (fuse k i j (k i+1)) else 0 := by
  rw [centre_rec _ h,centre_rec k h]
  simp_rw [level_caps h hj]
  have hi : level k i j i = k i+1 := put_left h _ _ _
  have he : level k i j j = k j-1 := put_right _ _ _ _ _
  rw [hi,he,min_eq_left hj.le]
  split
  · rw [min_eq_left (show k i+1 ≤ k j-1 by omega),sum_range_succ]
  · rw [show min (k i+1) (k j-1) = k i by omega,add_zero]

end IdealWidth
