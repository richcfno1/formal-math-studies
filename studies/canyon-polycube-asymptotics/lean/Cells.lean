import Strips

open Finset
namespace Canyon

abbrev Cell := ℤ × ℤ × ℤ
abbrev Shape := Finset Cell

def ht (x : Line) (i : ℕ) := x[i]?.getD 0

theorem ht_in {x : Line} {i : ℕ} (h : i < x.length) : ht x i ∈ x := by
  simp only [ht,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h

theorem ht_out {x : Line} {i : ℕ} (h : x.length ≤ i) : ht x i = 0 := by
  simp [ht,List.getElem?_eq_none h]

theorem ht_peak {x : Line} (h : x ≠ []) : ∃ i < x.length, ht x i = peak x := by
  obtain ⟨i,g,r⟩ := List.mem_iff_getElem.mp (peak_mem h)
  exact ⟨i,g,by simp [ht,List.getElem?_eq_getElem g,r]⟩

theorem ht_pos {x : Line} (h : pos x) (i : ℕ) : 0 < ht x i ↔ i < x.length := by
  by_cases k : i < x.length
  · exact iff_of_true (h _ (ht_in k)) k
  simp [ht_out (not_lt.mp k),k]

theorem ht_side (x : Line) (i : ℕ) : ht x i ≤ peak x := by
  rcases lt_or_ge i x.length with h|h
  · exact mem_le (ht_in h)
  rw [ht_out h]
  exact Nat.zero_le _

theorem ht_ext {x y : Line} (p : pos x) (q : pos y)
    (e : ∀ i, ht x i = ht y i) : x=y := by
  have r : ∀ i, i < x.length ↔ i < y.length := by
    intro i
    rw [← ht_pos p,← ht_pos q,e]
  apply List.ext_getElem (by have := r x.length; have := r y.length; omega)
  intro i h g
  simpa only [ht,List.getElem?_eq_getElem h,List.getElem?_eq_getElem g,Option.getD_some] using e i

theorem ht_sum (x : Line) (f : ℕ → ℕ) :
    (∑ j ∈ range x.length, f (ht x j)) = (x.map f).sum := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [List.map_cons,List.sum_cons,ht,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some] at *
    rw [ih,add_comm]

def touch (u v : Cell) : Prop :=
  |u.1-v.1| + |u.2.1-v.2.1| + |u.2.2-v.2.2| = 1

inductive Reach (P : Shape) : Cell → Prop where
  | root (h : (0,0,0) ∈ P) : Reach P (0,0,0)
  | add {u v : Cell} (hu : Reach P u) (hv : v ∈ P) (e : touch u v) : Reach P v

def Poly (P : Shape) : Prop :=
  (0,0,0) ∈ P ∧ (∀ w ∈ P, 0 < w.1 ∨ (w.1 = 0 ∧ (0 < w.2.1 ∨
    (w.2.1 = 0 ∧ 0 ≤ w.2.2)))) ∧ ∀ w ∈ P, Reach P w

def Rule (cut : ℤ) (P : Shape) : Prop :=
  (∀ a b c, (a,b,c) ∈ P → cut < a → (a-1,b,c) ∈ P) ∧
  (∀ a b c, (a,b,c) ∈ P → (∀ i, (i,b,c) ∈ P → i ≤ a) →
    (∀ i j, (i,j,c) ∈ P → i ≤ a) ∨ (∀ i k, (i,b,k) ∈ P → i ≤ a))

theorem stepBound {P : Shape} {v : Cell} (h : Reach P v)
    (f : Cell → ℤ) (z : f (0,0,0) = 0)
    (g : ∀ a b, touch a b → f b ≤ f a + 1) :
    ∀ i ∈ Icc 0 (f v), i ∈ P.image f := by
  induction h with
  | root h =>
    intro i hi
    rw [mem_Icc,z] at hi
    exact mem_image.mpr ⟨_,h,by omega⟩
  | @add a b _ hv e ih =>
    intro i hi
    rw [mem_Icc] at hi
    by_cases h : i=f b
    · exact mem_image.mpr ⟨b,hv,h.symm⟩
    exact ih _ (mem_Icc.mpr ⟨hi.1,by have := g a b e;omega⟩)

theorem coord {P : Shape} {v : Cell} (h : Reach P v)
    (f : Cell → ℤ) (z : f (0,0,0) = 0)
    (g : ∀ a b, touch a b → f b ≤ f a + 1) : f v < P.card := by
  have e := (card_le_card (stepBound h f z g)).trans card_image_le
  rw [Int.card_Icc] at e
  omega

def cube (n : ℕ) : Shape :=
  let s := Icc (-(n:ℤ)) (n:ℤ)
  s ×ˢ s ×ˢ s

theorem bounded {P : Shape} (h : Poly P) : P ⊆ cube P.card := by
  rintro ⟨a,b,c⟩ g
  have e := h.2.2 _ g
  have u := coord e (fun w => w.1) rfl (by intro i j w; unfold touch at w; simp only [abs_eq_max_neg] at w;omega)
  have v := coord e (fun w => -w.1) (by simp) (by intro i j w; unfold touch at w; simp only [abs_eq_max_neg] at w;omega)
  have r := coord e (fun w => w.2.1) rfl (by intro i j w; unfold touch at w; simp only [abs_eq_max_neg] at w;omega)
  have s := coord e (fun w => -w.2.1) (by simp) (by intro i j w; unfold touch at w; simp only [abs_eq_max_neg] at w;omega)
  have t := coord e (fun w => w.2.2) rfl (by intro i j w; unfold touch at w; simp only [abs_eq_max_neg] at w;omega)
  have m := coord e (fun w => -w.2.2) (by simp) (by intro i j w; unfold touch at w; simp only [abs_eq_max_neg] at w;omega)
  simp only [cube,mem_product,mem_Icc] at *
  omega

noncomputable def literalSet (cut : ℤ) (n : ℕ) : Finset Shape := by
  classical
  exact (cube n).powerset.filter fun P => Poly P ∧ Rule cut P ∧ P.card = n

theorem literal_mem {cut : ℤ} {n : ℕ} {P : Shape} :
    P ∈ literalSet cut n ↔ Poly P ∧ Rule cut P ∧ P.card = n := by
  classical
  simp only [literalSet,mem_filter,mem_powerset]
  exact ⟨And.right,fun h => ⟨h.2.2 ▸ bounded h.1,h⟩⟩

end Canyon
