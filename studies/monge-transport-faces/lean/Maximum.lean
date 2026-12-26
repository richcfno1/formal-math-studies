import NearCut

/-! A weighted maximum principle for the close-prefix subsystem. -/
namespace Monge
open Finset

variable {n m : ℕ} {a : Axis n → ℝ} {b : Axis m → ℝ} {h : ℝ} {x : Cut n m}

theorem half_weight {A B u v : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (hs : A+B ≤ h)
    (he : B*v^2 ≤ A*u^2) :
    2*|v*B| ≤ |u*h| ∧ (B*v^2 < A*u^2 → 2*|v*B| < |u*h|) := by
  have hprod : 4*B*A ≤ h^2 := by
    nlinarith only [sq_nonneg (A-B), mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ h + (A+B) by linarith)]
  have hu := mul_le_mul_of_nonneg_right hprod (sq_nonneg u)
  have hb' : 0 < 4*B := by linarith
  have hp : (2*|v*B|)^2 ≤ |u*h|^2 := by
    rw [mul_pow, sq_abs, sq_abs]
    linarith only [hu, mul_le_mul_of_nonneg_left he hb'.le]
  constructor
  · by_contra! hc
    nlinarith only [hp, mul_pos (sub_pos.mpr hc)
      (show 0 < 2*|v*B| + |u*h| by linarith [abs_nonneg (u*h)])]
  · intro hlt
    have hp' : (2*|v*B|)^2 < |u*h|^2 := by
      rw [mul_pow, sq_abs, sq_abs]
      linarith only [hu, mul_lt_mul_of_pos_left hlt hb']
    by_contra! hc
    nlinarith only [hp', mul_nonneg (sub_nonneg.mpr hc)
      (show 0 ≤ 2*|v*B| + |u*h| by linarith [abs_nonneg (u*h)])]

def energy (a : Axis n → ℝ) (b : Axis m → ℝ) (h : ℝ)
    (v : Cut n m → ℝ) (x : Cut n m) := weight a b h x * (v x)^2

def before (left : Bool) (x y : Cut n m) : Prop :=
  if left then orderKey y < orderKey x else orderKey x < orderKey y

noncomputable def flank (a : Axis n → ℝ) (b : Axis m → ℝ) (h : ℝ)
    (v : Cut n m → ℝ) (x : Cut n m) (left : Bool) : ℝ :=
  ∑ y, if (if left then orderKey y < orderKey x else orderKey x < orderKey y)
    then v y * entry a b h x y else 0

theorem split_row (ha : Admissible a b h) (v : Cut n m → ℝ) (hx : 0 < weight a b h x) :
    (∑ y, v y * entry a b h x y) =
      v x * h + flank a b h v x true + flank a b h v x false := by
  have hdiag : v x * h = ∑ y, if y = x then v y * h else 0 := by simp
  rw [hdiag, flank, flank, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases heq : y = x
  · subst y
    simp [entry_diag ha.1]
  by_cases he : entry a b h x y = 0
  · simp [heq, he]
  have har := (near_structure ha hx heq he).1
  rcases arc_order har with hlt | hlt
  · simp [heq,hlt,not_lt.mpr hlt.le]
  · simp [heq,hlt,not_lt.mpr hlt.le]

theorem isolate_flank (ha : Admissible a b h) (v : Cut n m → ℝ) (hx : 0 < weight a b h x)
    (left : Bool) :
    flank a b h v x left = 0 ∨
      ∃ y, before left x y ∧ 0 < weight a b h y ∧ weight a b h x + weight a b h y ≤ h ∧
        flank a b h v x left = v y * weight a b h y := by
  by_cases hs : ∃ y, before left x y ∧ entry a b h x y ≠ 0
  · right
    obtain ⟨y,hy,he⟩ := hs
    have hyx : y ≠ x := by
      intro hsame
      subst y
      cases left <;> simp [before] at hy
    obtain ⟨har,hw,hpos,hb⟩ := near_structure ha hx hyx he
    refine ⟨y,hy,hpos,hb,?_⟩
    unfold flank
    rw [sum_eq_single_of_mem y (mem_univ y)]
    · unfold before at hy
      rw [ite_eq_left hy, hw]
    · intro z _ hne
      by_cases hz : (if left then orderKey z < orderKey x else orderKey x < orderKey z)
      · rw [ite_eq_left hz]
        have hzx : z ≠ x := by
          intro hsame
          subst z
          cases left <;> simp at hz
        have hez : entry a b h x z = 0 := by
          by_contra hn
          apply hne
          apply arc_unique (near_structure ha hx hzx hn).1 har
          cases left <;> simp [before] at hy hz <;> first | exact Or.inl ⟨hz,hy⟩ | exact Or.inr ⟨hz,hy⟩
        rw [hez, mul_zero]
      · rw [ite_eq_right hz]
  · left
    unfold flank
    apply sum_eq_zero
    intro y _
    by_cases hy : (if left then orderKey y < orderKey x else orderKey x < orderKey y)
    · rw [ite_eq_left hy]
      have he : entry a b h x y = 0 := by
        by_contra hne
        exact hs ⟨y,hy,hne⟩
      rw [he, mul_zero]
    · rw [ite_eq_right hy]

end Monge
