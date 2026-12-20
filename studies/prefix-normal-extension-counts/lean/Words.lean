import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace Prefix
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

abbrev Word := List Bool
def wt (w : Word) := w.count true
def S (w : Word) (i : ℕ) := wt (w.take i)
def Normal (w : Word) : Prop :=
  ∀ i t, i + t ≤ w.length → (w.drop i |>.take t).count true ≤ S w t
def Starts (w : Word) : Prop := ∃ z, w = true :: z
def Fits (w x : Word) : Prop :=
  ∀ i t, t ≤ w.length → S x (i+t) ≤ S x i + S w t

def words (n : ℕ) := (univ : Finset (Fin n → Bool)).image List.ofFn
def good (w : Word) (m : ℕ) := (words m).filter (Fits w)
def exts (w : Word) (m : ℕ) := (words m).filter (fun x => Normal (w ++ x))
def ext (w : Word) (m : ℕ) := (exts w m).card
def Same (w v : Word) := ∀ m : ℕ, 0 < m → ext w m = ext v m

variable {w v x y : Word} {i j t m : ℕ}

@[simp] theorem mem_words : x ∈ words m ↔ x.length = m := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    simp
  · intro h
    subst m
    exact mem_image.mpr ⟨x.get,mem_univ _, List.ofFn_get _⟩

@[simp] theorem card_words : (words m).card = 2^m := by
  rw [words,card_image_of_injective _ List.ofFn_injective]
  simp

@[simp] theorem mem_good : x ∈ good w m ↔ x.length = m ∧ Fits w x := by simp [good]
@[simp] theorem mem_exts : x ∈ exts w m ↔ x.length = m ∧ Normal (w++x) := by simp [exts]
@[simp] theorem wt_nil : wt [] = 0 := rfl
@[simp] theorem wt_app (x y : Word) : wt (x++y) = wt x + wt y := List.count_append
@[simp] theorem S_zero (x : Word) : S x 0 = 0 := rfl
@[simp] theorem S_nil (i : ℕ) : S [] i = 0 := by simp [S]
theorem wt_le (x : Word) : wt x ≤ x.length := List.count_le_length
theorem S_len (x : Word) (i : ℕ) : S x i ≤ i :=
  (wt_le _).trans (by simp)
theorem S_sat (h : x.length ≤ i) : S x i = wt x := by
  simp [S,List.take_of_length_le h]
@[simp] theorem S_end (x : Word) : S x x.length = wt x := S_sat le_rfl
theorem S_take (x : Word) (i j : ℕ) : S (x.take i) j = S x (min j i) := by
  simp [S,List.take_take]
theorem S_drop (x : Word) (i j : ℕ) : S x (i+j) = S x i + S (x.drop i) j := by
  simp [S,List.take_add]
theorem S_app (x y : Word) (i : ℕ) : S (x++y) i = S x i + S y (i-x.length) := by
  simp [S,List.take_append]
theorem S_left (y : Word) (h : i ≤ x.length) : S (x++y) i = S x i := by
  simp [S_app,Nat.sub_eq_zero_of_le h]
theorem S_right (y : Word) (h : x.length ≤ i) :
    S (x++y) i = wt x + S y (i-x.length) := by rw [S_app,S_sat h]
@[simp] theorem S_after (x y : Word) (i : ℕ) :
    S (x++y) (x.length+i) = wt x + S y i := by simp [S_app,S_sat (Nat.le_add_right _ _)]
theorem S_mono (x : Word) (h : i ≤ j) : S x i ≤ S x j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [S_drop]
  omega
theorem S_le (x : Word) (i : ℕ) : S x i ≤ wt x :=
  (S_mono x (Nat.le_add_right i x.length)).trans_eq (S_sat (by omega))
theorem S_lip (x : Word) (h : i ≤ j) : S x j ≤ S x i + (j-i) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [S_drop]
  have := S_len (x.drop i) d
  omega

theorem eq_word (ℓ : x.length = y.length)
    (h : ∀ i, i ≤ x.length → S x i = S y i) : x = y := by
  apply List.ext_getElem ℓ
  intro i hi hj
  have s := h (i+1) hi
  have t := h i (by omega)
  simp only [S,List.take_succ_eq_append_getElem hi,List.take_succ_eq_append_getElem hj,
    wt_app] at s
  change wt (x.take i) = wt (y.take i) at t
  rw [t] at s
  have u := Nat.add_left_cancel s
  cases a : x[i] <;> cases b : y[i] <;> simp [a,b,wt] at *

theorem fits_check (h : ∀ i t, i+t ≤ x.length → t ≤ w.length →
    S x (i+t) ≤ S x i + S w t) : Fits w x := by
  intro i t ht
  by_cases hi : x.length ≤ i
  · rw [S_sat hi,S_sat (show x.length ≤ i+t by omega)]
    omega
  by_cases hl : i+t ≤ x.length
  · exact h i t hl ht
  have a := h i (x.length-i) (by omega) (by omega)
  rw [show i+(x.length-i)=x.length by omega,S_end] at a
  rw [S_sat (by omega)]
  exact a.trans (Nat.add_le_add_left (S_mono _ (by omega)) _)

theorem fits_iff : Fits w x ↔ ∀ i t, S (x.drop i) t ≤ S w t ∨ w.length < t := by
  constructor
  · intro h i t
    by_cases ht : t ≤ w.length
    · have a := h i t ht
      rw [S_drop] at a
      omega
    omega
  · intro h i t ht
    rw [S_drop]
    specialize h i t
    omega

theorem normal_iff : Normal w ↔ Fits w w := by
  constructor
  · intro h
    apply fits_check
    intro i t hl _
    rw [S_drop]
    exact Nat.add_le_add_left (h i t hl) _
  · intro h i t hi
    exact (fits_iff.mp h i t).resolve_right (by omega)

theorem Normal.sub (h : Normal w) (i t : ℕ) : S w (i+t) ≤ S w i + S w t := by
  by_cases ht : t ≤ w.length
  · exact normal_iff.mp h i t ht
  rw [S_sat (show w.length ≤ t by omega)]
  have := S_le w (i+t)
  omega

theorem Starts.len (h : Starts w) : 0 < w.length := by
  obtain ⟨z,rfl⟩ := h
  simp
theorem Starts.one (h : Starts w) : S w 1 = 1 := by obtain ⟨z,rfl⟩ := h; rfl
theorem Starts.pos (h : Starts w) : 0 < wt w := by
  have := h.one
  have := S_le w 1
  omega

theorem Fits.take (h : Fits w x) (j : ℕ) : Fits w (x.take j) := by
  apply fits_check
  intro i t hl ht
  simp only [List.length_take] at hl
  rw [S_take,S_take,min_eq_left (by omega),min_eq_left (by omega)]
  exact h i t ht
theorem Fits.drop (h : Fits w x) (j : ℕ) : Fits w (x.drop j) := by
  rw [fits_iff] at *
  intros i t
  rw [List.drop_drop]
  exact h _ _
theorem Fits.weaken (h : Fits v x) (hl : w.length ≤ v.length)
    (hs : ∀ i, i ≤ w.length → S v i ≤ S w i) : Fits w x := by
  intro i t ht
  exact (h i t (by omega)).trans (Nat.add_le_add_left (hs _ ht) _)

theorem Normal.fits (h : Normal (w++x)) : Fits w (w++x) := by
  refine (normal_iff.mp h).weaken (by simp) ?_
  exact fun _ ht => (S_left x ht).le
theorem Normal.tail (h : Normal (w++x)) : Fits w x := by
  simpa using h.fits.drop w.length

def zeros (n : ℕ) : Word := List.replicate n false
@[simp] theorem zeros_len (n : ℕ) : (zeros n).length = n := by simp [zeros]
@[simp] theorem wt_zeros (n : ℕ) : wt (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wt,zeros,List.replicate_succ] at *
                 exact ih
@[simp] theorem S_zeros (n i : ℕ) : S (zeros n) i = 0 := by
  have := S_le (zeros n) i
  simpa using this
theorem fits_zeros (w : Word) (n : ℕ) : Fits w (zeros n) := by
  intro i t _
  simp
theorem Fits.sep (hx : Fits w x) (hy : Fits w y) {c : ℕ} (hc : w.length ≤ c) :
    Fits w (x ++ (zeros c ++ y)) := by
  intro i t ht
  by_cases hi : x.length ≤ i
  · rw [S_right _ hi,S_right _ (show x.length ≤ i+t by omega)]
    simp only [S_app (zeros c),S_zeros,zeros_len,zero_add]
    have a := hy (i-x.length-c) t ht
    have b := S_mono y (show i+t-x.length-c ≤ i-x.length-c+t by omega)
    omega
  rw [S_left _ (show i ≤ x.length by omega),S_app,S_left _ (by simp; omega),S_zeros]
  have := hx i t ht
  omega

theorem Fits.pad (hx : Fits w x) (n : ℕ) : Fits w (x ++ zeros n) := by
  intro i t ht
  simpa only [S_app,S_zeros,Nat.add_zero] using hx i t ht
theorem Fits.front (hx : Fits w x) (n : ℕ) : Fits w (zeros n ++ x) := by
  intro i t ht
  simp only [S_app,S_zeros,zeros_len,zero_add]
  have := hx (i-n) t ht
  have := S_mono x (show i+t-n ≤ i-n+t by omega)
  omega

end
end Prefix
