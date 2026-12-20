import RankBlue

open Finset
namespace OddGrids

/-- Extend the increasing-chain height just enough to fix its right boundary. -/
noncomputable def paddedRank (R : Finset Point) (w r x y : ℤ) :=
  max (incRank R x y) (min y (x+r-w))

def rises (R : Finset Point) (w r : ℤ) (a : Point) :=
  paddedRank R w r a.1 a.2 < paddedRank R w r (a.1+1) (a.2+1)

noncomputable def blueLabel (R : Finset Point) (w r : ℤ) (a : Point) :=
  a.1+a.2-paddedRank R w r a.1 a.2

variable {w h r s x y X Y : ℤ} {R : Finset Point} {a b : Point}

theorem padded_mono (R : Finset Point) (w r : ℤ) (hx : x≤X) (hy : y≤Y) :
    paddedRank R w r x y ≤ paddedRank R w r X Y := by
  have := inc_mono R hx hy
  unfold paddedRank
  omega

theorem padded_lip (R : Finset Point) (w r : ℤ) (hx : x≤X) (hy : y≤Y) :
    paddedRank R w r X Y ≤ paddedRank R w r x y + (X-x)+(Y-y) := by
  have := inc_lipschitz R hx hy
  unfold paddedRank
  omega

theorem padded_coords (R : Finset Point) (hw : r ≤ w) (ha : a ∈ grid w h) :
    0 ≤ paddedRank R w r a.1 a.2 ∧ paddedRank R w r a.1 a.2 ≤ a.1 ∧
      paddedRank R w r a.1 a.2 ≤ a.2 := by
  have hg := box.mp ha
  have := inc_coords R hg.1.1 hg.2.1
  unfold paddedRank
  omega

theorem red_rises (ha : a ∈ R) (hg : a ∈ grid w h) (r : ℤ) : rises R w r a := by
  have hp := box.mp hg
  have := inc_grows ha hp.1.1 hp.2.1
  unfold rises paddedRank
  omega

theorem rise_cap (ha : rises R w r a) (hg : a ∈ grid w h)
    (hr : ∀ c ⊆ R, Increasing c → (c.card:ℤ) ≤ r) :
    paddedRank R w r a.1 a.2 < r := by
  obtain ⟨c,hc,ht,he⟩ := inc_choose R (a.1+1) (a.2+1)
  have := hr c (fun _ hp => (mem_inter.mp (hc hp)).1) ht
  have hp := box.mp hg
  unfold rises paddedRank at *
  omega

theorem rise_label_injective (ha : rises R w r a) (hb : rises R w r b)
    (he : paddedRank R w r a.1 a.2 = paddedRank R w r b.1 b.2)
    (hl : a.1-a.2+h-1=b.1-b.2+h-1) : a=b := by
  unfold rises at *
  have hx : a.1 = b.1 := by
    rcases lt_trichotomy a.1 b.1 with h'|h'|h'
    · have := padded_mono R w r (show a.1+1 ≤ b.1 by omega) (show a.2+1 ≤ b.2 by omega)
      omega
    · exact h'
    · have := padded_mono R w r (show b.1+1 ≤ a.1 by omega) (show b.2+1 ≤ a.2 by omega)
      omega
  exact Prod.ext hx (by omega)

theorem flat_label (ha : ¬rises R w r a) {j : ℤ} (hj : a.2 < h-j)
    (hx : a.1 < w) (hr : r ≤ h-j) :
    blueLabel R w r a < w+h-1-r-j := by
  have hl := padded_lip R w r (show a.1+1 ≤ w by omega) (show a.2+1 ≤ h-j by omega)
  have hh : r ≤ paddedRank R w r w (h-j) := by unfold paddedRank;omega
  unfold rises at ha
  unfold blueLabel
  omega

theorem flat_order (ha : ¬rises R w r a)
    (hx : a.1 ≤ b.1) (hy : a.2 ≤ b.2) (hne : a ≠ b) :
    blueLabel R w r a < blueLabel R w r b := by
  let X := max b.1 (a.1+1)
  let Y := max b.2 (a.2+1)
  have hl := padded_lip R w r (show a.1+1 ≤ X by unfold X; omega)
    (show a.2+1 ≤ Y by unfold Y; omega)
  have hm := padded_mono R w r (show b.1 ≤ X by unfold X;omega)
    (show b.2 ≤ Y by unfold Y;omega)
  have hd : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
    by_contra! hc
    exact hne (Prod.ext hc.1 hc.2)
  unfold rises at ha
  unfold blueLabel
  unfold X Y at *
  omega

end OddGrids
