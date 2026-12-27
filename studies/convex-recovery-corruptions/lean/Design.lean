import Bounds

/-! A closed-form separated design. Clipping the affine progression in
the shifted coordinates preserves the upper stride bound. -/

namespace Recovery
open Finset
noncomputable section

variable {s d e b : Finset ℕ} {m n h k i j u v : ℕ}
variable {x δ y : ℕ → ℝ} {f g : ℝ → ℝ} {R t a z : ℝ}

variable {q w : ℕ} {τ r : ℝ}

def capacity (m : ℕ) (τ : ℝ) := 1 - ((m:ℝ)-1)*τ

def start (h : ℕ) (τ R : ℝ) := R-((h:ℝ)-1)*τ

def jump (h : ℕ) (τ R : ℝ) := 4*R-h*τ

def offset (m h : ℕ) (τ R : ℝ) (i : ℕ) :=
  min (capacity m τ) (start h τ R + (↑(i/h):ℝ)*jump h τ R)

def design (m h : ℕ) (τ R : ℝ) (i : ℕ) := i*τ + offset m h τ R i

theorem offset_mono (hB : 0 ≤ jump h τ R) (hij : i ≤ j) :
    offset m h τ R i ≤ offset m h τ R j := by
  apply min_le_min le_rfl
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.div_le_div_right hij)) hB) _

theorem offset_step (hB : 0 ≤ jump h τ R) (hh : 0 < h) :
    offset m h τ R (i+h) ≤ offset m h τ R i + jump h τ R := by
  unfold offset
  rw [Nat.add_div_right i hh,Nat.cast_add,Nat.cast_one, ← min_add_add_right]
  apply min_le_min (le_add_of_nonneg_right hB)
  exact le_of_eq (by ring)

theorem design_separated (hB : 0 ≤ jump h τ R) : Separated m (design m h τ R) τ := by
  intro i j hij _
  unfold design
  linarith [offset_mono (m:=m) hB hij]

theorem design_grid (hτ : Spacing m τ) (hA : 0 ≤ start h τ R) (hB : 0 ≤ jump h τ R) :
    Grid m (design m h τ R) := by
  constructor
  · intro i hi
    have hi' : (i:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hi
    have hL : 0 ≤ capacity m τ := sub_nonneg.mpr hτ.fits
    have ho : 0 ≤ offset m h τ R i :=
      le_min hL (add_nonneg hA (mul_nonneg (Nat.cast_nonneg _) hB))
    refine ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hτ.nonneg) ho,?_⟩
    have ht : offset m h τ R i ≤ capacity m τ := min_le_left _ _
    unfold capacity at ht
    unfold design
    nlinarith [hτ.nonneg]
  intro i j hij _
  unfold design
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hτ.nonneg)
    (offset_mono hB hij)

theorem capacity_bound (b : Blocks m h q w) (hc : 0 ≤ slack h q w τ R) :
    capacity m τ ≤ 2*start h τ R + ((q:ℝ)-1)*jump h τ R := by
  unfold capacity start jump
  rw [b.total]
  push_cast
  unfold slack at hc
  linarith

theorem design_layout (b : Blocks m h q w) (hA : 0 ≤ start h τ R)
    (hB : 0 ≤ jump h τ R) (hc : 0 ≤ slack h q w τ R) :
    Layout m h (design m h τ R) R := by
  have hh := b.size
  constructor
  · have h1 : offset m h τ R (h-1) ≤ start h τ R := by
      unfold offset
      rw [Nat.div_eq_of_lt (by omega : h-1 < h)]
      simp
    unfold design
    rw [Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one]
    unfold start at h1
    linarith
  · have h1 : capacity m τ - start h τ R ≤ offset m h τ R (m-h) := by
      refine le_min (sub_le_self _ hA) ?_
      have he : (m-h)/h = q-1 := by
        rw [b.last,Nat.add_comm,Nat.add_mul_div_right _ _ hh.1,Nat.div_eq_of_lt b.rem,
          Nat.zero_add]
      rw [he,Nat.cast_sub b.pos,Nat.cast_one]
      linarith [capacity_bound b hc]
    unfold capacity start at h1
    unfold design
    rw [Nat.cast_sub hh.2]
    linarith
  intro i _
  unfold design
  rw [Nat.cast_add]
  have h1 := offset_step (m:=m) (i:=i) hB hh.1
  unfold jump at h1
  linarith

theorem construct (b : Blocks m h q w) (hτ : Spacing m τ) (hr : radius h q w τ ≤ R) :
    Grid m (design m h τ R) ∧ Separated m (design m h τ R) τ ∧
    Layout m h (design m h τ R) R := by
  obtain ⟨ha,hb,hc⟩ := (radius_iff b.pos).mp hr
  have hA : 0 ≤ start h τ R := sub_nonneg.mpr ha
  have hB : 0 ≤ jump h τ R := sub_nonneg.mpr hb
  exact ⟨design_grid hτ hA hB,design_separated hB, design_layout b hA hB hc⟩

def CanDo (m u v : ℕ) (r τ R : ℝ) : Prop :=
  ∃ x, Grid m x ∧ Separated m x τ ∧ Recover (range m) x (fun _ => r) u v R

theorem design_iff (b : Blocks m (u+v+v+1) q w) (hτ : Spacing m τ) (hr : 0 ≤ r) :
    CanDo m u v r τ R ↔ r+radius (u+v+v+1) q w τ ≤ R := by
  constructor
  · rintro ⟨x,hx,hs,hc⟩
    have ha := lower b hs hx hτ ((stride (R:=R-r) hx b.size.2 hr).mp (by
      rw [add_sub_cancel];exact hc))
    linarith
  intro hw
  obtain ⟨hx,hs,hl⟩ := construct (R:=R-r) b hτ (by linarith)
  have h := (stride hx b.size.2 hr).mpr hl
  rw [add_sub_cancel] at h
  exact ⟨_,hx,hs,h⟩

end
end Recovery
