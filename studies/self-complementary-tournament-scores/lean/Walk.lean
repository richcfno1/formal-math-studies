import Target
namespace Score
noncomputable section
abbrev W := List Bool

def ht : W → ℤ
| [] => 0
| true::w => ht w + 1
| false::w => ht w - 1

def dn : W → ℕ
| [] => 0
| true::w => dn w
| false::w => dn w + 1

def area : W → ℤ
| [] => 0
| true::w => area w + dn w
| false::w => area w - dn w

def Bal (u : W) := ht u = 0
def Good (u : W) : Prop := ∀ x y : W, u = x ++ y → Bal x → 0 ≤ area x
def Low (u : W) : Prop := ∀ x y : W, u = x ++ y → Bal y → y ≠ [] → area y < 0
def flip (w : W) := w.map Bool.not

@[simp] theorem ht_add (u v : W) : ht (u ++ v) = ht u + ht v := by
  induction u with
  | nil => simp [ht]
  | cons a u ih => cases a <;> simp [ht,ih] <;> omega

@[simp] theorem dn_add (u v : W) : dn (u ++ v) = dn u + dn v := by
  induction u with
  | nil => simp [dn]
  | cons a u ih => cases a <;> simp [dn,ih]; omega

theorem area_add (u v : W) : area (u ++ v) = area u + area v + ht u * dn v := by
  induction u with
  | nil => simp [ht,area]
  | cons a u ih => cases a <;> simp [ht,area,ih] <;> ring

theorem measure (w : W) : ht w + 2*dn w = (w.length:ℤ) := by
  induction w with
  | nil => simp [ht,dn]
  | cons a u ih => cases a <;> simp [ht,dn] <;> omega

@[simp] theorem bal_nil : Bal [] := rfl
theorem Bal.add {x y : W} (a : Bal x) (b : Bal y) : Bal (x++y) := by
  unfold Bal at *
  simp [a,b]
theorem Bal.left {x y : W} (a : Bal (x++y)) (b : Bal y) : Bal x := by
  unfold Bal at *
  simpa [b] using a
theorem Bal.right {x y : W} (a : Bal (x++y)) (b : Bal x) : Bal y := by
  unfold Bal at *
  simpa [b] using a
theorem Bal.area {x : W} (a : Bal x) (y : W) : area (x++y) = area x + area y := by
  unfold Bal at a
  rw [area_add,a,zero_mul,add_zero]
theorem Bal.len {x : W} (a : Bal x) : x.length = 2*dn x := by
  unfold Bal at a
  have p := measure x
  omega

@[simp] theorem flip_twice (w : W) : flip (flip w) = w := by
  simp [flip,Function.comp_def]
@[simp] theorem flip_add (x y : W) : flip (x++y) = flip x ++ flip y := by simp [flip]
@[simp] theorem flip_len (w : W) : (flip w).length = w.length := by simp [flip]
@[simp] theorem flip_ht (w : W) : ht (flip w) = -ht w := by
  induction w with
  | nil => rfl
  | cons a x h => cases a <;> simp [flip] at * <;> simp [ht,h] <;> omega

@[simp] theorem rev_ht (w : W) : ht w.reverse = ht w := by
  induction w with
  | nil => rfl
  | cons a x h => cases a <;> simp [ht,h]; omega

theorem flip_area (w : W) :
    2*(area w + area (flip w)) = (w.length:ℤ) - (ht w)^2 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : (dn (flip w):ℤ) = dn w + ht w := by
      have q := measure (flip w)
      rw [flip_ht,flip_len] at q
      have v := measure w
      omega
    cases a
    · change 2*(area (false::w)+area (true::flip w)) = _
      simp only [area,ht,h,List.length_cons,Nat.cast_add,Nat.cast_one]
      linear_combination ih
    · change 2*(area (true::w)+area (false::flip w)) = _
      simp only [area,ht,h,List.length_cons,Nat.cast_add,Nat.cast_one]
      linear_combination ih

theorem rev_area (w : W) :
    area w + area w.reverse = (dn w:ℤ)*(ht w+1) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a
    · rw [List.reverse_cons,area_add,rev_ht]
      simp only [area,ht,dn,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linear_combination ih
    · rw [List.reverse_cons,area_add,rev_ht]
      simp only [area,ht,dn,Nat.cast_zero]
      linear_combination ih

end
end Score
