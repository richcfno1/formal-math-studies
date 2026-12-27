import Transport
import Mathlib.Data.Fintype.Sum

/-! Symbolic elimination with a distinguished budget coordinate. Rows carry
constant real coefficients. Only two eliminations are needed in this study. -/

noncomputable section
namespace IV
open Finset

variable {n : ℕ}


variable {ι : Type} [Fintype ι]

theorem scalar_feasible (a b : ι → ℝ) :
    (∃ x, ∀ i, x * a i ≤ b i) ↔
    (∀ i, a i = 0 → 0 ≤ b i) ∧
    ∀ i j, a i < 0 → 0 < a j → 0 ≤ a j * b i - a i * b j := by
  have h : ∀ i j, a i < 0 → 0 < a j →
      (0 ≤ a j * b i - a i * b j ↔ b i / a i ≤ b j / a j) := by
    intro i j hi hj
    rw [div_le_iff_of_neg hi, div_mul_eq_mul_div, div_le_iff₀ hj]
    constructor <;> intro <;> linarith
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun i hi => by simpa [hi] using hx i, fun i j hi hj => ?_⟩
    exact (h i j hi hj).mpr (((div_le_iff_of_neg hi).mpr (hx i)).trans
      ((le_div_iff₀ hj).mpr (hx j)))
  rintro ⟨h0,hp⟩
  by_cases hl : (univ.filter fun i => a i < 0).Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_max_image _ (fun j => b j / a j) hl
    refine ⟨b i / a i,fun j => ?_⟩
    rcases lt_trichotomy (a j) 0 with hj|hj|hj
    · exact (div_le_iff_of_neg hj).mp (hm j (mem_filter.mpr ⟨mem_univ _,hj⟩))
    · simpa [hj] using h0 j hj
    · exact (le_div_iff₀ hj).mp ((h i j (mem_filter.mp hi).2 hj).mp
        (hp i j (mem_filter.mp hi).2 hj))
  have hn : ∀ i, 0 ≤ a i := fun i => le_of_not_gt fun hi =>
    hl ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  by_cases hu : (univ.filter fun i => 0 < a i).Nonempty
  · obtain ⟨i,_,hm⟩ := exists_min_image _ (fun j => b j / a j) hu
    refine ⟨b i / a i,fun j => ?_⟩
    rcases (hn j).eq_or_lt with hj|hj
    · simpa [← hj] using h0 j hj.symm
    · exact (le_div_iff₀ hj).mp (hm j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  refine ⟨0,fun j => ?_⟩
  rw [zero_mul]
  exact h0 j (le_antisymm (le_of_not_gt fun hj =>
    hu ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩) (hn j))

structure Clause where
  a : ℝ
  b : ℝ
  c : ℝ
  t : ℝ

def Sat (f : ι → Clause) (x y z : ℝ) : Prop :=
  ∀ i, x * (f i).a + y * (f i).b ≤ (f i).c + z * (f i).t

def Mon (f : ι → Clause) := ∀ i, 0 ≤ (f i).t

abbrev Step (ι : Type) := ι ⊕ (ι × ι)

def elim (f : ι → Clause) : Step ι → Clause
  | .inl i =>
    if (f i).a = 0 then ⟨(f i).b, 0, (f i).c, (f i).t⟩ else ⟨0,0,0,0⟩
  | .inr (i,j) =>
    if (f i).a < 0 ∧ 0 < (f j).a then
      ⟨(f j).a * (f i).b - (f i).a * (f j).b, 0,
       (f j).a * (f i).c - (f i).a * (f j).c,
       (f j).a * (f i).t - (f i).a * (f j).t⟩
    else ⟨0,0,0,0⟩

variable {f : ι → Clause} {y z : ℝ}

omit [Fintype ι] in
theorem Mon.afterElim (h : Mon f) : Mon (elim f) := by
  rintro (i|⟨i,j⟩) <;> simp only [elim] <;> split
  · exact h i
  · exact le_rfl
  next hp =>
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hp.1.le (h j)).trans
      (mul_nonneg hp.2.le (h i)))
  · exact le_rfl

theorem elim_iff : Sat (elim f) y 0 z ↔ ∃ x, Sat f x y z := by
  have h : (∃ x, Sat f x y z) ↔
      ∃ x, ∀ i, x * (f i).a ≤ (f i).c + z * (f i).t - y * (f i).b := by
    simp only [Sat, le_sub_iff_add_le]
  rw [h,scalar_feasible (fun i => (f i).a) (fun i => (f i).c + z * (f i).t - y * (f i).b)]
  constructor
  · intro hs
    constructor
    · intro i hi
      have hc := hs (.inl i)
      simp only [elim,ite_eq_left hi] at hc
      linarith
    · intro i j hi hj
      have hc := hs (.inr (i,j))
      simp only [elim,ite_eq_left (And.intro hi hj)] at hc
      linarith
  · rintro ⟨h0,hp⟩ (i|⟨i,j⟩) <;> simp only [elim] <;> split
    next hi => linarith [h0 i hi]
    · simp
    next hij => linarith [hp i j hij.1 hij.2]
    · simp

variable [Nonempty ι]

def bound (f : ι → Clause) : ℝ := max 0 (peak fun i =>
  if 0 < (f i).t then -(f i).c / (f i).t else 0)

theorem bound_iff (h : Mon f) (hf : ∃ w, Sat f 0 0 w) :
    bound f ≤ z ↔ 0 ≤ z ∧ Sat f 0 0 z := by
  rw [bound, max_le_iff]
  obtain ⟨w,hw⟩ := hf
  constructor
  · rintro ⟨hz,hp⟩
    refine ⟨hz,fun i => ?_⟩
    rcases (h i).eq_or_lt with ht|ht
    · simpa [← ht] using hw i
    · have he := (le_peak _ i).trans hp
      rw [ite_eq_left ht, div_le_iff₀ ht] at he
      linarith
  · rintro ⟨hz,hs⟩
    refine ⟨hz,peak_le fun i => ?_⟩
    split
    next hi => exact (div_le_iff₀ hi).mpr (by linarith [hs i])
    · exact hz

theorem projection_iff (h : Mon f) (hf : ∃ x y w, Sat f x y w) :
    bound (elim (elim f)) ≤ z ↔ 0 ≤ z ∧ ∃ x y, Sat f x y z := by
  obtain ⟨x,y,w,hw⟩ := hf
  rw [bound_iff h.afterElim.afterElim ⟨w,elim_iff.mpr ⟨y,elim_iff.mpr ⟨x,hw⟩⟩⟩]
  simp only [elim_iff]
  exact and_congr_right' (by rw [exists_comm])

end IV
