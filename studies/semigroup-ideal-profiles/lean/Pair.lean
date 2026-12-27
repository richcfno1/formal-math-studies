import Layers

/-! Decompose a chosen pair of columns into symmetric chains.
Their labels are the minimum of a downward and an upward distance. -/
namespace IdealWidth
open Finset

variable {ι : Type} [DecidableEq ι]

def put (x : Vec ι) (i j : ι) (a b : ℕ) :=
  Function.update (Function.update x i a) j b

def label (k : Vec ι) (i j : ι) (x : Vec ι) := min (k i-x i) (x j)
def pack (i j : ι) (c : ℕ) (x : Vec ι) := put x i j 0 (x i+x j-c)
def fuse (k : Vec ι) (i j : ι) (c : ℕ) := put k i j 0 (k i+k j-2*c)
def splitPair (k : Vec ι) (i j : ι) (c : ℕ) (z : Vec ι) :=
  put z i j (min (k i-c) (z j)) (c+(z j-(k i-c)))

variable {i j : ι} {k x y z : Vec ι} {c : ℕ}

theorem put_left (h : i ≠ j) (x : Vec ι) (a b : ℕ) : put x i j a b i = a := by
  simp [put,h]

theorem put_right (x : Vec ι) (i j : ι) (a b : ℕ) : put x i j a b j = b := by
  simp [put]

theorem put_other {u : ι} (hi : u ≠ i) (hj : u ≠ j) (x : Vec ι) (a b : ℕ) :
    put x i j a b u = x u := by simp [put,hi,hj]

theorem put_le {a b u v : ℕ} (ha : a ≤ u) (hb : b ≤ v)
    (h : ∀ t, t ≠ i → t ≠ j → x t ≤ y t) : put x i j a b ≤ put y i j u v := by
  intro t
  by_cases ht : t = j
  · subst t
    rw [put_right,put_right]
    exact hb
  by_cases he : t = i
  · subst t
    rw [put_left ht,put_left ht]
    exact ha
  rw [put_other he ht,put_other he ht]
  exact h t he ht

omit [DecidableEq ι] in
theorem label_bound (hx : x ≤ k) (i j : ι) : label k i j x ≤ min (k i) (k j) := by
  unfold label
  have : x j ≤ k j := hx j
  omega

theorem pack_le (hx : x ≤ k) (hc : label k i j x = c) :
    pack i j c x ≤ fuse k i j c := by
  have : x j ≤ k j := hx j
  have : x i ≤ k i := hx i
  unfold label at hc
  exact put_le le_rfl (by omega) (fun t _ _ => hx t)

theorem unpack (h : i ≠ j) (hx : x ≤ k) (hc : label k i j x = c) :
    splitPair k i j c (pack i j c x) = x := by
  funext u
  unfold splitPair pack
  rw [put_right]
  have : x i ≤ k i := hx i
  unfold label at hc
  by_cases hi : u = i
  · subst u
    rw [put_left h]
    omega
  by_cases hj : u = j
  · subst u
    rw [put_right]
    omega
  rw [put_other hi hj,put_other hi hj]

theorem pack_order (h : i ≠ j) (hx : x ≤ k) (hy : y ≤ k)
    (hc : label k i j x = c) (he : label k i j y = c) (ha : pack i j c x ≤ pack i j c y) :
    x ≤ y := by
  have hm : splitPair k i j c (pack i j c x) ≤ splitPair k i j c (pack i j c y) :=
    put_le (min_le_min le_rfl (ha j)) (Nat.add_le_add_left (Nat.sub_le_sub_right (ha j) _) _)
      (fun t _ _ => ha t)
  rwa [unpack h hx hc,unpack h hy he] at hm

theorem split_spec (h : i ≠ j) (hc : c ≤ min (k i) (k j)) (hz : z ≤ fuse k i j c) :
    splitPair k i j c z ≤ k ∧ label k i j (splitPair k i j c z) = c ∧
      pack i j c (splitPair k i j c z) = z := by
  have hi : z i ≤ fuse k i j c i := hz i
  have hj : z j ≤ fuse k i j c j := hz j
  rw [fuse,put_left h] at hi
  rw [fuse,put_right] at hj
  unfold splitPair label pack
  rw [put_left h,put_right]
  refine ⟨?_,by omega,?_⟩
  · intro t
    change put z i j (min (k i-c) (z j)) (c+(z j-(k i-c))) t ≤ k t
    by_cases he : t = i
    · subst t
      rw [put_left h]
      omega
    by_cases hf : t = j
    · subst t
      rw [put_right]
      omega
    rw [put_other he hf]
    simpa only [fuse,put_other he hf] using hz t
  · funext t
    by_cases he : t = i
    · subst t
      rw [put_left h]
      omega
    by_cases hf : t = j
    · subst t
      rw [put_right]
      omega
    rw [put_other he hf,put_other he hf]

variable [Fintype ι]

theorem wt_put (h : i ≠ j) (x : Vec ι) (a b : ℕ) :
    wt (put x i j a b) + x i + x j = wt x + a + b := by
  have ha := wt_update x i a
  have hb := wt_update (Function.update x i a) j b
  rw [Function.update_of_ne h.symm] at hb
  unfold put
  omega

theorem wt_pack (h : i ≠ j) (hc : label k i j x = c) :
    wt (pack i j c x) + c = wt x := by
  unfold label at hc
  unfold pack
  have := wt_put h x 0 (x i+x j-c)
  omega

theorem wt_fuse (h : i ≠ j) (hc : c ≤ min (k i) (k j)) :
    wt (fuse k i j c) + 2*c = wt k := by
  unfold fuse
  have := wt_put h k 0 (k i+k j-2*c)
  omega

theorem fewer (h : i ≠ j) (hi : 0 < k i) (hj : 0 < k j) (c : ℕ) :
    dims (fuse k i j c) < dims k := by
  apply card_lt_card
  constructor
  · intro u hu
    rw [mem_filter] at hu ⊢
    refine ⟨hu.1,?_⟩
    by_cases he : u = i
    · exact he.symm ▸ hi
    by_cases hf : u = j
    · exact hf.symm ▸ hj
    simpa only [fuse,put_other he hf] using hu.2
  · intro ht
    have := (mem_filter.mp (ht (mem_filter.mpr ⟨mem_univ _,hi⟩))).2
    simp [fuse,put_left h] at this

end IdealWidth
