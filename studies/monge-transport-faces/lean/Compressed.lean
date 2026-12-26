import Maximum
import Mathlib.Data.Finset.Max

/-! No separation assumption on unequal cumulative masses. -/
namespace Monge
open Finset

variable {n m : ℕ} {a : Axis n → ℝ} {b : Axis m → ℝ} {h : ℝ}
    {v w : Cut n m → ℝ} {C D : Grid n m}

noncomputable def samples (a : Axis n → ℝ) (b : Axis m → ℝ) (h : ℝ)
    (v : Cut n m → ℝ) (x : Cut n m) :=
  signal a b h v (target a b x).1 (target a b x).2

theorem samples_eq (a : Axis n → ℝ) (b : Axis m → ℝ) (h : ℝ) (v : Cut n m → ℝ)
    (x : Cut n m) : samples a b h v x = ∑ y, v y * entry a b h x y := rfl

theorem no_peak (ha : Admissible a b h) (hz : ∀ x, samples a b h v x = 0)
    {x : Cut n m} (hx : 0 < weight a b h x) (hv : v x ≠ 0)
    (hmax : ∀ y, energy a b h v y ≤ energy a b h v x)
    (hearly : ∀ y, orderKey y < orderKey x → energy a b h v y < energy a b h v x) : False := by
  have hpos : 0 < |v x * h| := abs_pos.mpr (mul_ne_zero hv ha.1.ne')
  have hleft : 2*|flank a b h v x true| < |v x * h| := by
    rcases isolate_flank ha v hx true with he | ⟨y,hy,hp,hb,he⟩
    · simpa [he] using hpos
    rw [he]
    exact (half_weight hx.le hp hb (hmax y)).2 (hearly y (by simpa [before] using hy))
  have hright : 2*|flank a b h v x false| ≤ |v x * h| := by
    rcases isolate_flank ha v hx false with he | ⟨y,_,hp,hb,he⟩
    · simpa [he] using hpos.le
    rw [he]
    exact (half_weight hx.le hp hb (hmax y)).1
  have hsum := hz x
  rw [samples_eq, split_row ha v hx] at hsum
  have hn : -(v x * h) = flank a b h v x true + flank a b h v x false := by linarith
  have hi := abs_add_le (flank a b h v x true) (flank a b h v x false)
  rw [← hn, abs_neg] at hi
  linarith

theorem near_zero (ha : Admissible a b h) (hz : ∀ x, samples a b h v x = 0)
    (u : Cut n m) (hu : 0 < weight a b h u) : v u = 0 := by
  by_contra hv
  let E := energy a b h v
  have hpos : 0 < E u := mul_pos hu (sq_pos_of_ne_zero hv)
  obtain ⟨w,_,hw⟩ := exists_max_image univ E ⟨u,mem_univ _⟩
  let T := univ.filter fun x => E x = E w
  have hw' : w ∈ T := mem_filter.mpr ⟨mem_univ _,rfl⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image T orderKey ⟨w,hw'⟩
  have heq := (mem_filter.mp hx).2
  have hmax (y) : E y ≤ E x := (hw y (mem_univ y)).trans_eq heq.symm
  have hex : 0 < E x := hpos.trans_le (hmax u)
  have hxw : 0 < weight a b h x := by
    by_contra! h
    exact hex.not_ge (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
  have hxv : v x ≠ 0 := by
    intro h
    simp [E,energy,h] at hex
  apply no_peak ha hz hxw hxv hmax
  intro y hy
  exact (hmax y).lt_of_ne fun he =>
    hy.not_ge (hmin y (mem_filter.mpr ⟨mem_univ _, he.trans heq⟩))

theorem samples_kernel (ha : Admissible a b h) (hz : ∀ x, samples a b h v x = 0) :
    ∀ x, v x = 0 := by
  intro u
  by_contra hv
  let T := univ.filter fun x => v x ≠ 0
  have hu : u ∈ T := mem_filter.mpr ⟨mem_univ _,hv⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image T (fun y => |skew a b y|) ⟨u,hu⟩
  have hnx := (mem_filter.mp hx).2
  have hfar : h ≤ |skew a b x| :=
    le_of_not_gt fun hs => hnx (near_zero ha hz x (weight_pos.mpr hs))
  have he := hz x
  rw [samples_eq, sum_eq_single_of_mem x (mem_univ _)] at he
  · rw [entry_diag ha.1] at he
    exact mul_ne_zero hnx ha.1.ne' he
  · intro y _ hyx
    by_cases hne : v y = 0
    · rw [hne, zero_mul]
    have he' : entry a b h x y = 0 := by
      by_contra hn
      exact (far_decreases ha hfar hyx hn).not_ge
        (hmin y (mem_filter.mpr ⟨mem_univ _,hne⟩))
    rw [he',mul_zero]

theorem samples_injective (ha : Admissible a b h) :
    Function.Injective (samples a b h) := by
  intro v w he
  have hz (x) : samples a b h (v - w) x = 0 := by
    have heq := congrFun he x
    simp only [samples_eq, Pi.sub_apply, sub_mul, sum_sub_distrib] at heq ⊢
    exact sub_eq_zero.mpr heq
  exact sub_eq_zero.mp (funext (samples_kernel ha hz))

theorem compressed_inverse (ha : Admissible a b h) :
    samples a b h (bend C) = samples a b h (bend D) ↔ SameCost C D :=
  (samples_injective ha).eq_iff.trans sameCost_iff.symm

end Monge
