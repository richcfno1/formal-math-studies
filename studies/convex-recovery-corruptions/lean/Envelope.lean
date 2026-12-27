import Design

/-! Two extremal designs and the total increments available between any
two indices. The latter include overlaps at the first partial step. -/

namespace Recovery
open Finset
noncomputable section

variable {s d e b : Finset ℕ} {m n h k i j u v : ℕ}
variable {x δ y : ℕ → ℝ} {f g : ℝ → ℝ} {R t a z : ℝ}

variable {q w : ℕ} {τ r : ℝ}

structure Plan (m h : ℕ) (τ R : ℝ) (x : ℕ → ℝ) : Prop where
  grid : Grid m x
  sep : Separated m x τ
  layout : Layout m h x R

def mirror (m : ℕ) (x : ℕ → ℝ) (i : ℕ) := 1-x (m-1-i)

theorem Plan.swap (p : Plan m h τ R x) (hm : h ≤ m) (hh : 0 < h) :
    Plan m h τ R (mirror m x) := by
  constructor
  · constructor
    · intro i hi
      rw [mem_range] at hi
      have hx := p.grid.sites (m-1-i) (mem_range.mpr (by omega))
      unfold mirror UnitI
      constructor <;> linarith [hx.1,hx.2]
    intro i j hij hj
    unfold mirror
    exact sub_le_sub_left (p.grid.mono (by omega) (by omega)) _
  · intro i j hij hj
    have hx := p.sep (show m-1-j ≤ m-1-i by omega) (by omega)
    rw [Nat.cast_sub (by omega : j ≤ m-1), Nat.cast_sub (by omega : i ≤ m-1)] at hx
    unfold mirror
    linarith
  constructor
  · rw [mirror, show m-1-(h-1) = m-h by omega]
    exact p.layout.last
  · rw [mirror, show m-1-(m-h) = h-1 by omega]
    linarith [p.layout.first]
  intro i hi
  have ha := p.layout.step (m-1-(i+h)) (by omega)
  rw [show m-1-(i+h)+h = m-1-i by omega] at ha
  unfold mirror
  linarith

theorem Plan.upper (p : Plan m h τ R x) (hm : h ≤ m) (hh : 0 < h) (hi : i < m) :
    x i ≤ design m h τ R i := by
  have ha := p.sep (show i ≤ m-1 by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at ha
  have h1 := Nat.mod_lt i hh
  have h2 : i%h + i/h*h = i := by rw [Nat.add_comm,Nat.mul_comm,Nat.div_add_mod]
  have hb := p.sep (show i%h ≤ h-1 by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one] at hb
  have hc := p.layout.iterate (i%h) (i/h) (by rw [h2]; exact hi)
  rw [h2] at hc
  have h3 : (↑(i%h):ℝ) + ↑(i/h)*h = i := by exact_mod_cast h2
  rw [design,offset,← min_add_add_left]
  unfold capacity start jump
  refine le_min ?_ ?_
  · linarith [(p.grid.sites (m-1) (mem_range.mpr (by omega))).2]
  linarith [p.layout.first,congrArg (· * τ) h3]

theorem Plan.lower (p : Plan m h τ R x) (hm : h ≤ m) (hh : 0 < h) (hi : i < m) :
    mirror m (design m h τ R) i ≤ x i := by
  have hx := (p.swap hm hh).upper hm hh (show m-1-i < m by omega)
  rw [mirror,show m-1-(m-1-i) = i by omega] at hx
  unfold mirror
  linarith

def count (h i j : ℕ) := (i-j+(h-1))/h

def fee (h : ℕ) (τ R : ℝ) (i j : ℕ) :=
  ((i:ℝ)-j)*τ + (count h i j : ℝ)*jump h τ R

theorem count_le (hh : 0 < h) : count h i j ≤ k ↔ i ≤ j+k*h := by
  rw [count,Nat.div_le_iff_le_mul hh]
  omega

theorem count_triangle (hh : 0 < h) :
    count h i j ≤ count h i k + count h k j := by
  have h1 := (count_le (i:=i) (j:=k) hh).mp le_rfl
  have h2 := (count_le (i:=k) (j:=j) hh).mp le_rfl
  rw [count_le hh,Nat.add_mul]
  omega

theorem fee_triangle (hh : 0 < h) (hB : 0 ≤ jump h τ R) :
    fee h τ R i j ≤ fee h τ R i k + fee h τ R k j := by
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (count_triangle (i:=i) (j:=j) (k:=k) hh)
  rw [Nat.cast_add] at ht
  unfold fee
  linarith [mul_le_mul_of_nonneg_right ht hB]

theorem fee_zero (hh : 0 < h) (i : ℕ) : fee h τ R i i = 0 := by
  have hc : count h i i = 0 := Nat.eq_zero_of_le_zero ((count_le hh).mpr (by simp))
  simp [fee,hc]

theorem Plan.increment (p : Plan m h τ R x) (b : Blocks m h q w)
    (hτ : Spacing m τ) (hi : i < m) (hj : j < m) :
    x i ≤ x j + fee h τ R i j := by
  have hA := (radius_iff b.pos).mp (Recovery.lower b p.sep p.grid hτ p.layout)
  have hB : 0 ≤ jump h τ R := sub_nonneg.mpr hA.2.1
  have aux (k i : ℕ) (hi : i < m) (hk : i ≤ j+k*h) :
      x i ≤ x j + ((i:ℝ)-j)*τ + k*jump h τ R := by
    induction k generalizing i with
    | zero =>
      simp only [zero_mul,Nat.add_zero] at hk
      push_cast
      linarith [p.sep hk hj]
    | succ k ih =>
      rw [Nat.succ_mul] at hk
      push_cast
      by_cases ho : i ≤ j
      · linarith [p.sep ho hj,hB,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hB]
      by_cases hh : h ≤ i
      · have h1 := ih (i-h) (by omega) (by omega)
        rw [Nat.cast_sub hh] at h1
        have h2 := p.layout.step (i-h) (by omega)
        rw [Nat.sub_add_cancel hh] at h2
        unfold jump at h1 ⊢
        linarith
      have hsize := b.size
      have h1 := p.sep (show i ≤ h-1 by omega) (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one] at h1
      have h2 := p.sep (Nat.zero_le j) hj
      rw [Nat.cast_zero] at h2
      have h3 : (2:ℝ) ≤ h := by exact_mod_cast (show 2 ≤ h by omega)
      have h4 : start h τ R ≤ jump h τ R := by
        unfold start jump
        nlinarith [hτ.nonneg,hA.1]
      unfold start at h4
      linarith [p.layout.first,(p.grid.sites 0 (mem_range.mpr (by omega))).1,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hB]
  rw [fee,← add_assoc]
  exact aux _ _ hi ((count_le b.size.1).mp le_rfl)

end
end Recovery
