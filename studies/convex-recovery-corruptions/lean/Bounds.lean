import Stride

/-! Exact lower bound and location stability for sensors constrained to
be separated. The quotient and remainder record complete and partial blocks. -/

namespace Recovery
open Finset
noncomputable section

variable {s d e b : Finset ℕ} {m n h k i j u v : ℕ}
variable {x δ y : ℕ → ℝ} {f g : ℝ → ℝ} {R t a z : ℝ}

variable {q w : ℕ} {τ r : ℝ}

structure Blocks (m h q w : ℕ) : Prop where
  pos : 0 < q
  rem : w < h
  total : m = q*h+w

def Separated (m : ℕ) (x : ℕ → ℝ) (τ : ℝ) : Prop :=
  ∀ ⦃i j⦄, i ≤ j → j < m → ((j:ℝ)-i)*τ ≤ x j-x i

structure Spacing (m : ℕ) (τ : ℝ) : Prop where
  nonneg : 0 ≤ τ
  le : τ ≤ 1
  fits : ((m:ℝ)-1)*τ ≤ 1

def radius (h q w : ℕ) (τ : ℝ) : ℝ :=
  max (((h:ℝ)-1)*τ) (max (h*τ/4) ((1+(h-(w:ℝ)-1)*τ)/(4*q-2)))

def anchor (h j k : ℕ) (τ R : ℝ) : ℝ :=
  R - (h-1-(j:ℝ))*τ + 4*k*R

def slack (h q w : ℕ) (τ R : ℝ) : ℝ :=
  (4*q-2:ℝ)*R - 1 - (h-(w:ℝ)-1)*τ

theorem quotient (hm : h ≤ m) (hh : 0 < h) : Blocks m h (m/h) (m%h) :=
  ⟨Nat.div_pos hm hh,Nat.mod_lt _ hh,by rw [mul_comm]; exact (Nat.div_add_mod _ _).symm⟩

theorem Blocks.size (b : Blocks m h q w) : 0 < h ∧ h ≤ m := by
  have he := b.total
  have hp := b.pos
  have hw := b.rem
  constructor
  · omega
  nlinarith

theorem Blocks.last (b : Blocks m h q w) : m-h = (q-1)*h+w := by
  have hq := b.pos
  rw [Nat.sub_mul,one_mul,b.total]
  have : h ≤ q*h := by nlinarith
  omega

theorem Blocks.inside (b : Blocks m h q w) (hj : j < h) (hk : k < q) :
    j+k*h < m := by
  rw [b.total]
  nlinarith

theorem Layout.iterate (hl : Layout m h x R) (i k : ℕ) (hi : i+k*h < m) :
    x (i+k*h)-x i ≤ 4*k*R := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at hi ⊢
    push_cast
    linarith [ih (by omega),hl.step (i+k*h) hi]

theorem pinned (b : Blocks m h q w) (hs : Separated m x τ) (hl : Layout m h x R)
    (hw : w ≤ j) (hj : j < h) (hk : k < q) :
    0 ≤ anchor h j k τ R - x (j+k*h) ∧
    anchor h j k τ R - x (j+k*h) ≤ slack h q w τ R := by
  have hi := b.inside hj hk
  have hend := b.inside hj (show q-1 < q by omega)
  have hm := b.size
  have h1 := hs (show j ≤ h-1 by omega) (show h-1 < m by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one] at h1
  have h2 := hs (show m-h ≤ j+(q-1)*h by rw [b.last]; omega) hend
  rw [b.last,Nat.cast_add,Nat.cast_add] at h2
  have he : j+k*h+(q-1-k)*h = j+(q-1)*h := by
    rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le (by omega : k ≤ q-1)]
  have h3 := hl.iterate (j+k*h) (q-1-k) (by rw [he]; exact hend)
  rw [he,Nat.cast_sub (by omega : k ≤ q-1),Nat.cast_sub (by omega : 1 ≤ q),
    Nat.cast_one] at h3
  have h4 := hl.last
  rw [b.last] at h4
  unfold anchor slack
  exact ⟨by linarith [hl.first,hl.iterate j k hi],by linarith⟩

theorem radius_iff (hq : 0 < q) : radius h q w τ ≤ R ↔
    ((h:ℝ)-1)*τ ≤ R ∧ h*τ ≤ 4*R ∧ 0 ≤ slack h q w τ R := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  rw [radius,max_le_iff,max_le_iff,div_le_iff₀ (by norm_num : (0:ℝ) < 4),
    div_le_iff₀ (by linarith : (0:ℝ) < 4*q-2)]
  unfold slack
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,by linarith,by linarith⟩

theorem lower (b : Blocks m h q w) (hs : Separated m x τ) (hx : Grid m x)
    (hτ : Spacing m τ) (hl : Layout m h x R) : radius h q w τ ≤ R := by
  have hh := b.size
  have hf := hs (Nat.zero_le (h-1)) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_zero,Nat.cast_one] at hf
  have h1 : ((h:ℝ)-1)*τ ≤ R := by
    linarith [hl.first,(hx.sites 0 (mem_range.mpr (by omega))).1]
  have hp := pinned b hs hl (le_refl w) b.rem (show 0 < q from b.pos)
  refine (radius_iff b.pos).mpr ⟨h1,?_,hp.1.trans hp.2⟩
  by_cases hm : h < m
  · have h2 := hs (Nat.zero_le h) hm
    have h3 := hl.step 0 (by omega)
    simp only [Nat.cast_zero,sub_zero,Nat.zero_add] at h2 h3
    exact h2.trans h3
  by_cases h2 : 2 ≤ h
  · have ht : (2:ℝ) ≤ h := by exact_mod_cast h2
    nlinarith [hτ.nonneg]
  have h3 : m = 1 := by omega
  have h4 : h = 1 := by omega
  have ha := hl.first
  have hb := hl.last
  rw [h4] at ha ⊢
  rw [h3,h4] at hb
  norm_num at ha hb ⊢
  linarith [hτ.le]

end
end Recovery
