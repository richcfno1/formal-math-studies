import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Periodic schedules in gap coordinates

Index the m high-capacity seasons in reverse chronological order.
Gap g(i) goes from pulse i+1 to pulse i and includes the latter update.
-/

namespace Season
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {n k a b s : ℕ} {i j : ZMod m}
  {g h : ZMod m → ℕ} {r A t : ℝ}

def Timing (g : ZMod m → ℕ) (n : ℕ) : Prop := (∀ i, 1 ≤ g i) ∧ ∑ i, g i = n

def lag (g : ZMod m → ℕ) (i : ZMod m) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, g (i+j)

def ShiftMean (c : ZMod m → ℝ) : Prop := (∀ j, 0 ≤ c j) ∧ ∑ j, c j=1

def mixture (c : ZMod m → ℝ) (h : ZMod m → ℝ) (i : ZMod m) : ℝ :=
  ∑ j, c j * h (i-j)

def Evenly (g : ZMod m → ℕ) (n : ℕ) : Prop :=
  ∀ i k, k<m → lag g i k = k*n/m ∨ lag g i k = k*n/m+1

theorem rotate_sum {M : Type} [AddCommMonoid M] (f : ZMod m → M) (a : ZMod m) :
    ∑ i, f (i+a) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

theorem sum_mod {M : Type} [AddCommMonoid M] (f : ZMod m → M) :
    ∑ j ∈ range m, f (j:ZMod m) = ∑ i, f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => f j) m]
  let e : Fin m ≃ ZMod m :=
    ⟨fun j => j.val,fun i => ⟨i.val,ZMod.val_lt _⟩,
      fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt),fun i => ZMod.natCast_zmod_val _⟩
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem timed_pos (hg : Timing g n) : m ≤ n := by
  have hh := sum_le_sum (s := univ) fun i _ => hg.1 i
  simpa [hg.2,ZMod.card] using hh

theorem length_pos (hg : Timing g n) : 0 < n :=
  (NeZero.pos m).trans_le (timed_pos hg)

omit [NeZero m] in
section
@[simp] theorem lag_zero (g : ZMod m → ℕ) (i : ZMod m) : lag g i 0=0 := by simp [lag]
@[simp] theorem lag_one (g : ZMod m → ℕ) (i : ZMod m) : lag g i 1=g i := by simp [lag]

theorem lag_succ (g : ZMod m → ℕ) (i : ZMod m) (k : ℕ) :
    lag g i (k+1) = g i + lag g (i+1) k := by
  rw [lag,lag,sum_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  rw [add_comm]
  refine congrArg (g i + ·) (sum_congr rfl fun j _ => ?_)
  rw [← add_assoc, add_right_comm]

end

theorem lag_period (hg : Timing g n) (i : ZMod m) : lag g i m=n := by
  rw [lag,sum_mod (fun j => g (i+j))]
  simp_rw [add_comm i]
  rw [rotate_sum,hg.2]

theorem lag_total (hg : Timing g n) (k : ℕ) : ∑ i, lag g i k = k*n := by
  unfold lag
  rw [sum_comm]
  simp_rw [rotate_sum,hg.2]
  simp

theorem lag_bound (hg : Timing g n) (i : ZMod m) (hk : k ≤ m) : lag g i k ≤ n := by
  rw [← lag_period hg i]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => Nat.zero_le _)

theorem lag_positive (hg : Timing g n) (i : ZMod m) (k : ℕ) : k ≤ lag g i k := by
  have hh := sum_le_sum (s := range k) (fun j _ => hg.1 (i+j))
  simpa [lag] using hh

omit [NeZero m] in
theorem lag_cast (g : ZMod m → ℕ) (i : ZMod m) (k : ℕ) :
    (lag g i k:ℝ) = ∑ j ∈ range k, (g (i+j):ℝ) := by simp [lag]

theorem lag_mix {c : ZMod m → ℝ}
    (he : ∀ i, (g i:ℝ) = mixture c (fun i => h i) i) (i : ZMod m) (k : ℕ) :
    (lag g i k:ℝ) = mixture c (fun i => lag h i k) i := by
  rw [lag_cast]
  simp only [he,mixture,lag_cast,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [sub_add_eq_add_sub]

theorem mixture_total {c : ZMod m → ℝ} (hc : ShiftMean c) (f : ZMod m → ℝ) :
    ∑ i, mixture c f i = ∑ i, f i := by
  unfold mixture
  rw [sum_comm]
  simp only [sub_eq_add_neg,← mul_sum,rotate_sum,← sum_mul,hc.2,one_mul]

theorem mixture_of_constant {c : ZMod m → ℝ} (hc : ShiftMean c) (x : ℝ) (i : ZMod m) :
    mixture c (fun _ => x) i=x := by rw [mixture,← sum_mul,hc.2,one_mul]

def mechanical (m n : ℕ) (i : ZMod m) : ℕ := (i.val+1)*n/m - i.val*n/m

theorem floor_split (m n j : ℕ) [NeZero m] :
    j*n/m = (j%m)*n/m + j/m*n := by
  have he : j*n = (j%m)*n + m*(j/m*n) := by
    rw [← mul_assoc,← add_mul,Nat.mod_add_div]
  rw [he,Nat.add_mul_div_left _ _ (NeZero.pos m)]

theorem mechanical_cast (n j : ℕ) :
    mechanical m n j = (j+1)*n/m - j*n/m := by
  have he : (j+1)*n = (j%m+1)*n + m*(j/m*n) := by
    rw [← mul_assoc,← add_mul,add_right_comm,Nat.mod_add_div]
  rw [mechanical,ZMod.val_natCast,floor_split m n j,he,
    Nat.add_mul_div_left _ _ (NeZero.pos m)]
  omega

theorem lag_mechanical (n k : ℕ) (i : ZMod m) :
    lag (mechanical m n) i k = (i.val+k)*n/m - i.val*n/m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : lag (mechanical m n) i (k+1) =
        lag (mechanical m n) i k + mechanical m n (i+k) := sum_range_succ _ _
    have h₁ := Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_add_right i.val k)) (c := m)
    have h₂ := Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ (i.val+k))) (c := m)
    rw [hs,ih,show i+(k:ZMod m)=↑(i.val+k) by rw [Nat.cast_add,ZMod.natCast_zmod_val],
      mechanical_cast,← Nat.add_assoc]
    rw [add_comm]
    exact Nat.sub_add_sub_cancel h₂ h₁

theorem floor_window (j l m : ℕ) [NeZero m] :
    (j+l)/m - j/m = l/m ∨ (j+l)/m - j/m = l/m+1 := by
  have hm := NeZero.pos m
  have h₁ := Nat.mod_add_div j m
  have h₂ := Nat.mod_add_div l m
  have h₃ := Nat.mod_add_div (j+l) m
  have hr := Nat.mod_lt j hm
  have hs := Nat.mod_lt l hm
  have ht := Nat.mod_lt (j+l) hm
  have hu : j/m + l/m ≤ (j+l)/m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    rw [mul_comm,mul_add]
    omega
  have hv : (j+l)/m ≤ j/m + l/m + 1 := by
    by_contra! h
    have h' := Nat.mul_le_mul_left m (Nat.succ_le_iff.mpr h)
    rw [Nat.succ_eq_add_one,mul_add,mul_add,mul_add] at h'
    omega
  rcases hu.eq_or_lt with he|he
  · left
    rw [← he,Nat.add_sub_cancel_left]
  · right
    rw [le_antisymm hv he,add_assoc,Nat.add_sub_cancel_left]

theorem mechanical_even (m n : ℕ) [NeZero m] : Evenly (mechanical m n) n := by
  intro i k _
  rw [lag_mechanical,add_mul]
  exact floor_window _ _ _

theorem mechanical_timing (hn : m ≤ n) : Timing (mechanical m n) n := by
  constructor
  · intro i
    rw [← lag_one (mechanical m n) i]
    have hh := lag_mechanical n 1 i
    have he := floor_window (i.val*n) n m
    have ht : 1 ≤ n/m := (Nat.le_div_iff_mul_le (NeZero.pos m)).mpr (by simpa)
    rw [hh,add_mul,one_mul]
    omega
  · have he := lag_mechanical n m (0:ZMod m)
    have hr : lag (mechanical m n) 0 m = ∑ i, mechanical m n i := by
      simpa [lag] using sum_mod (mechanical m n)
    rw [hr] at he
    simpa [Nat.mul_div_cancel_left _ (NeZero.pos m)] using he

end
end Season
