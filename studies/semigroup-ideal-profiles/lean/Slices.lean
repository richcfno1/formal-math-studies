import Pair

namespace IdealWidth
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {i j : ι} {k : Vec ι} {A : Finset (Vec ι)} {c : ℕ}

def band (k : Vec ι) (i j : ι) (c : ℕ) (A : Finset (Vec ι)) :=
  A.filter fun x => label k i j x = c

def folded (k : Vec ι) (i j : ι) (c : ℕ) (A : Finset (Vec ι)) :=
  (band k i j c A).image (pack i j c)

omit [Fintype ι] [DecidableEq ι] in
theorem band_mem {x : Vec ι} : x ∈ band k i j c A ↔ x ∈ A ∧ label k i j x = c :=
  mem_filter

theorem sum_bands (ha : A ⊆ cube k) (i j : ι) :
    A.card = ∑ c ∈ range (min (k i) (k j)+1), (band k i j c A).card := by
  symm
  apply sum_card_fiberwise_eq_card_filter _ _ _ |>.trans
  congr 1
  refine filter_true_of_mem ?_
  intro x hx
  exact mem_range.mpr (Nat.lt_succ_of_le (label_bound (cube_iff.mp (ha hx)) i j))

theorem folded_card (h : i ≠ j) (ha : A ⊆ cube k) (c : ℕ) :
    (folded k i j c A).card = (band k i j c A).card := by
  apply card_image_iff.mpr
  intro x hx y hy he
  obtain ⟨ha',hx'⟩ := band_mem.mp hx
  obtain ⟨hb',hy'⟩ := band_mem.mp hy
  have ht := congrArg (splitPair k i j c) he
  rwa [unpack h (cube_iff.mp (ha ha')) hx',unpack h (cube_iff.mp (ha hb')) hy'] at ht

theorem folded_sub (ha : A ⊆ cube k) (i j : ι) (c : ℕ) :
    folded k i j c A ⊆ cube (fuse k i j c) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨h₁,h₂⟩ := band_mem.mp hx
  exact cube_iff.mpr (pack_le (cube_iff.mp (ha h₁)) h₂)

theorem folded_free (h : i ≠ j) (ha : A ⊆ cube k) (hf : Free A) (c : ℕ) :
    Free (folded k i j c A) := by
  intro x hx y hy he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨h₁,h₂⟩ := band_mem.mp hu
  obtain ⟨h₃,h₄⟩ := band_mem.mp hv
  rw [hf u h₁ v h₃ (pack_order h (cube_iff.mp (ha h₁)) (cube_iff.mp (ha h₃)) h₂ h₄ he)]

theorem middle_fold (h : i ≠ j) (hc : c ≤ min (k i) (k j)) :
    folded k i j c (layer k (wt k / 2)) = layer (fuse k i j c) (wt (fuse k i j c)/2) := by
  have ht := wt_fuse h hc
  ext z
  rw [folded,mem_image,layer_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hl,he⟩ := band_mem.mp hx
    obtain ⟨hx',hw⟩ := layer_iff.mp hl
    exact ⟨pack_le hx' he,by have := wt_pack h he; omega⟩
  · rintro ⟨hz,hw⟩
    obtain ⟨hl,he,hf⟩ := split_spec h hc hz
    have := wt_pack h he
    rw [hf] at this
    exact ⟨_,band_mem.mpr ⟨layer_iff.mpr ⟨hl,by omega⟩,he⟩,hf⟩

theorem layer_sub (k : Vec ι) (r : ℕ) : layer k r ⊆ cube k := filter_subset _ _

theorem centre_rec (k : Vec ι) (h : i ≠ j) :
    centre k = ∑ c ∈ range (min (k i) (k j)+1), centre (fuse k i j c) := by
  unfold centre
  rw [sum_bands (layer_sub k _) i j]
  refine sum_congr rfl ?_
  intro c hc
  rw [← folded_card h (layer_sub k _),middle_fold h (Nat.le_of_lt_succ (mem_range.mp hc))]

end IdealWidth
