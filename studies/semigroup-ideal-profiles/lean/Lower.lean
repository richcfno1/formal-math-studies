import Inversions

namespace IdealWidth
open Finset

variable {d h r q : ℕ} {S : Set ℕ} {A : Family}

/-- Any coordinate staircase lying below the actual thresholds yields
a constructive lower bound. -/
theorem inner_stair (hs : Numerical d S) (hq : 0 < q) (hr : r ≤ d)
    (hk : stair d q r ≤ coords d S) (h : ℕ) :
    Attains S h (profile h (stair d q r)) := by
  have ht := ordinary_numerical hq d r
  have sub : S ⊆ ordinary d q r :=
    (inclusion (closed hs (self_normal hs)) (closed ht (self_normal ht))).mpr
      (by rw [ordinary_coords hq hr]; exact hk)
  obtain ⟨B,⟨hb,he⟩,hn⟩ := ordinary_attains hq hr h
  exact ⟨B,⟨fun I hi => ⟨(hb I hi).1,fun a ha b h' => (hb I hi).2 a ha b (sub h')⟩,he⟩,hn⟩

theorem guaranteed (hs : Numerical d S) (h : ℕ) :
    Attains S h (profile h (stair d 1 0)) :=
  inner_stair hs (by decide) (Nat.zero_le _) (fun i => by
    simpa [stair] using Nat.succ_le_of_lt (positive_coords hs i)) _

def Exact (S : Set ℕ) (h b : ℕ) :=
  Attains S h b ∧ ∀ A, Admissible S h A → A.card ≤ b

/-- The extra coordinate has span zero for ordinary width.
The innermost slice leaves only a single nonconstant column. -/
theorem two_width (k : Vec (Fin 2)) : profile 0 k = min (k 0) (k 1)+1 := by
  let i : Option (Fin 2) := some 0
  let j : Option (Fin 2) := some 1
  have hn : i ≠ j := by decide
  have hc (c : ℕ) : centre (fuse (liftVec 0 k) i j c) = 1 := by
    let v := fuse (liftVec 0 k) i j c
    have hz (a : Option (Fin 2)) (ha : a ≠ j) : v a = 0 := by
      match a with
      | none => exact put_other (by decide : none ≠ i) ha _ _ _
      | some t =>
        have he : some t = i := by
          change some t ≠ some 1 at ha
          have : t ≠ 1 := fun ht => ha (by rw [ht])
          change some t = some 0
          rw [show t = 0 by omega]
        rw [he]
        exact put_left hn _ _ _
    apply le_antisymm _ (centre_pos _)
    apply card_le_one.mpr
    intro x hx y hy
    have le (x y : Vec (Option (Fin 2))) (h' : x ≤ v) (hj : x j ≤ y j) : x ≤ y := by
      intro a
      by_cases he : a = j
      · subst a
        exact hj
      exact (h' a).trans ((hz a he).le.trans (Nat.zero_le _))
    have hd := free_layer v (wt v/2)
    rcases le_total (x j) (y j) with ht|ht
    · exact hd _ hx _ hy (le x y (layer_iff.mp hx).1 ht)
    · exact (hd _ hy _ hx (le y x (layer_iff.mp hy).1 ht)).symm
  unfold profile
  rw [centre_rec _ hn]
  simp_rw [hc]
  simp [i,j,liftVec]

theorem multiplicity_three (hs : Numerical 2 S) :
    Exact S 0 (min (coords 2 S 0) (coords 2 S 1)+1) := by
  refine ⟨?_,fun A ha => (profile_bound hs ha).trans_eq (two_width _)⟩
  let a := min (coords 2 S 0) (coords 2 S 1)
  have hp : 0 < a := lt_min (positive_coords hs _) (positive_coords hs _)
  have hl : stair 2 a 0 ≤ coords 2 S := by
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [stair,a]
  have := inner_stair hs hp (r := 0) (by decide) hl 0
  rw [two_width] at this
  simpa [stair,a] using this

end IdealWidth
