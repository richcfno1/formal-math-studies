import Curvature

/-! One layer of a placement difference can always be transferred. -/
noncomputable section
namespace Drift
open Finset

def up (x y : Plan) (h i : ℕ) := if x i + h < y i then x i + 1 else x i

def down (x y : Plan) (h i : ℕ) := if x i + h < y i then y i - 1 else y i

def Unit (K : ℕ) (x u : Plan) := ∀ i ≤ K+1, u i = x i ∨ u i = x i + 1

def distance (K : ℕ) (x y : Plan) := ∑ i ∈ range (K+2), dist (x i) (y i)

variable {K M N : ℕ} {x y : Plan}

theorem up_layout (hx : Layout K N x) (hy : Layout K M y) (h : ℕ) :
    Layout K (if N+h < M then N+1 else N) (up x y h) := by
  refine ⟨by simp [up,hx.1,hy.1],by simp [up,hx.2.1,hy.2.1],?_⟩
  intro i j hi hj
  have h1 := hx.2.2 i j hi hj
  have h2 := hy.2.2 i j hi hj
  unfold up
  split <;> split <;> omega

theorem down_layout (hx : Layout K N x) (hy : Layout K M y) (h : ℕ) :
    Layout K (if N+h < M then M-1 else M) (down x y h) := by
  refine ⟨by simp [down,hx.1,hy.1],by simp [down,hx.2.1,hy.2.1],?_⟩
  intro i j hi hj
  have h1 := hx.2.2 i j hi hj
  have h2 := hy.2.2 i j hi hj
  unfold down
  split <;> split <;> omega

theorem transfers (hx : Layout K N x) (hy : Layout K M y) (h : ℕ) :
    SpanShift K x y (up x y h) (down x y h) := by
  intro i j hi hj
  have h1 := hx.2.2 i j hi hj
  have h2 := hy.2.2 i j hi hj
  unfold Shift lengthAt up down
  by_cases ht : x i+h < y i <;> by_cases hs : x j+h < y j <;>
    simp only [ht,hs,↓reduceIte,Nat.add_sub_add_right]
  · left; constructor <;> first | trivial | omega
  · right; right; exact ⟨by omega,by omega,by omega⟩
  · right; left; exact ⟨by omega,by omega,by omega⟩
  · left; constructor <;> trivial

theorem reverse_transfers (hx : Layout K N x) (hy : Layout K M y) (h : ℕ) :
    SpanShift K y x (down x y h) (up x y h) := by
  intro i j hi hj
  have hh := transfers hx hy h i j hi hj
  unfold Shift at *
  omega

theorem transfer_unit (K : ℕ) (x y : Plan) (h : ℕ) :
    Unit K x (up x y h) ∧ Unit K (down x y h) y := by
  constructor <;> intro i _ <;> simp only [up,down] <;> split <;> omega

theorem distance_down (h : ∃ i ≤ K+1, x i < y i) :
    distance K x (down x y 0) < distance K x y := by
  obtain ⟨i,hi,hh⟩ := h
  unfold distance
  apply sum_lt_sum
  · intro j _
    unfold dist down
    split <;> omega
  · refine ⟨i,mem_range.mpr (by omega),?_⟩
    unfold dist down
    split <;> omega

theorem distance_up (h : ∃ i ≤ K+1, y i < x i) :
    distance K x (up y x 0) < distance K x y := by
  obtain ⟨i,hi,hh⟩ := h
  unfold distance
  apply sum_lt_sum
  · intro j _
    unfold dist up
    split <;> omega
  · refine ⟨i,mem_range.mpr (by omega),?_⟩
    unfold dist up
    split <;> omega

theorem blend_congr (D : Field) {f g : ℕ → ℕ → ℝ} {k j : ℕ} (hkj : k < j)
    (h : ∀ i t, i < t → t ≤ j → f i t = g i t) :
    blend D f k j = blend D g k j := by
  induction k generalizing j with
  | zero => exact h _ _ hkj le_rfl
  | succ k ih =>
    rw [blend,blend,ih (by omega) h,ih (Nat.lt_succ_self k)
      (fun i t hi ht => h i t hi (by omega)),h _ _ hkj le_rfl]

variable (D : Field)

def Local (K N : ℕ) (x : Plan) := Layout K N x ∧
  ∀ u, Layout K N u → (Unit K x u ∨ Unit K u x) → traverse D x K N ≤ traverse D u K N

def Best (K N : ℕ) (x : Plan) := Layout K N x ∧
  ∀ y, Layout K N y → traverse D x K N ≤ traverse D y K N

theorem local_total (h : Local D K N x) (hu : Layout K N y) (hh : Unit K x y ∨ Unit K y x) :
    total D x K ≤ total D y K := by
  simpa only [representation D h.1,representation D hu] using h.2 _ hu hh

theorem local_loss (h : Local D K N x) (hy : Layout K N y) :
    total D x K + loss D K N x y ≤ total D y K := by
  induction m : distance K x y using Nat.strong_induction_on generalizing y with
  | ind m ih =>
    by_cases h1 : ∃ i ≤ K+1, x i < y i
    · have hu := up_layout h.1 hy 0
      have hv := down_layout h.1 hy 0
      simp only [Nat.add_zero,lt_self_iff_false,↓reduceIte] at hu hv
      have hm := distance_down h1
      rw [m] at hm
      have h₁ := ih _ hm hv rfl
      have h₂ := local_total D h hu (.inl (transfer_unit _ _ _ _).1)
      linarith only [h₁,h₂,shift_total D h.1 hy (transfers h.1 hy 0)]
    by_cases h2 : ∃ i ≤ K+1, y i < x i
    · have hu := up_layout hy h.1 0
      have hv := down_layout hy h.1 0
      simp only [Nat.add_zero,lt_self_iff_false,↓reduceIte] at hu hv
      have hm := distance_up h2
      rw [m] at hm
      have h₁ := ih _ hm hu rfl
      have h₂ := local_total D h hv (.inr (transfer_unit _ _ _ _).2)
      linarith only [h₁,h₂,shift_total D h.1 hy (reverse_transfers hy h.1 0)]
    push Not at h1 h2
    have he (i : ℕ) (hi : i ≤ K+1) : x i = y i := le_antisymm (h2 i hi) (h1 i hi)
    have e (i j : ℕ) (hi : i < j) (hj : j ≤ K+1) : lengthAt x i j = lengthAt y i j := by
      rw [lengthAt,lengthAt,he i (by omega),he j hj]
    have h0 : loss D K N x y = loss D K N x x := by
      apply blend_congr _ (Nat.lt_succ_self K)
      intro i j hi hj
      rw [e i j hi hj]
    rw [h0,loss_self,add_zero]
    exact le_of_eq (blend_congr D (Nat.lt_succ_self K)
      fun i j hi hj => congrArg (pureTime D) (e i j hi hj))

theorem local_iff : Local D K N x ↔ Best D K N x := by
  constructor
  · intro h
    refine ⟨h.1, fun y hy => ?_⟩
    rw [representation _ h.1,representation _ hy]
    exact (le_add_of_nonneg_right (loss_nonneg _ _ _ _ _)).trans (local_loss _ h hy)
  · exact fun h => ⟨h.1,fun y hy _ => h.2 y hy⟩

theorem stability (hx : Best D K N x) (hy : Layout K N y) :
    loss D K N x y ≤ traverse D y K N - traverse D x K N := by
  rw [representation _ hx.1,representation _ hy]
  linarith only [local_loss D ((local_iff _).mpr hx) hy]

end Drift
