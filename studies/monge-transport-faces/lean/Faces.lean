import DenseProbe
import Mathlib.Data.Finset.Max

/-! From the same observations recover the entire optimal face. -/
namespace Monge
open Finset

variable {n m : ℕ} {a : Axis n → ℝ} {b : Axis m → ℝ} {h : ℝ} {P C D : Grid n m}

def Separated (a : Axis n → ℝ) (b : Axis m → ℝ) (h : ℝ) : Prop :=
  ∀ x, skew a b x = 0 ∨ h ≤ |skew a b x|

theorem separation_exists (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    ∃ h, Admissible a b h ∧ Separated a b h := by
  classical
  let S := (univ.image a ∪ univ.image b) ∪ univ.image (fun x => |skew a b x|)
  let T := S.filter fun x => 0 < x
  have ha' (i) : a i ∈ T :=
    mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))),ha i⟩
  have hb' (j) : b j ∈ T :=
    mem_filter.mpr ⟨mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j))),hb j⟩
  obtain ⟨h,hh,hmin⟩ := exists_min_image T id ⟨_,ha' 0⟩
  refine ⟨h, ⟨(mem_filter.mp hh).2, fun i => hmin _ (ha' i), fun j => hmin _ (hb' j)⟩, ?_⟩
  intro x
  by_cases hx : skew a b x = 0
  · exact Or.inl hx
  exact Or.inr (hmin _ (mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ x)),
    abs_pos.mpr hx⟩))

theorem cost_ray (a : Axis n → ℝ) (b : Axis m → ℝ) (h : ℝ) (P : Grid n m)
    (x : Cut n m) :
    cost (ray a b h x) P =
      ramp h (skew a b x) * (levels (rows P) x.1 - rect P x) +
      ramp h (-skew a b x) * (levels (cols P) x.2 - rect P x) := by
  let F : Grid n m := fun i _ => if i.val ≤ x.1.val then 1 else 0
  let G : Grid n m := fun _ j => if j.val ≤ x.2.val then 1 else 0
  have hr : cost F P = levels (rows P) x.1 := by
    unfold cost levels front rows
    apply sum_congr rfl
    intro i _
    by_cases hi : i.val ≤ x.1.val <;> simp [F,hi,Nat.lt_succ_iff]
  have hc : cost G P = levels (cols P) x.2 := by
    unfold cost levels front cols
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases hj : j.val ≤ x.2.val <;> simp [G,hj,Nat.lt_succ_iff]
  rw [← hr, ← hc, ← cost_box]
  unfold cost
  simp only [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hi : i.val ≤ x.1.val <;> by_cases hj : j.val ≤ x.2.val <;>
    simp [F, G, ray, box, Nat.lt_succ_iff, hi, hj]
  split_ifs <;> first | omega | ring

theorem ray_identity (hh : 0 ≤ h) (hp : Plan a b P) (x : Cut n m) :
    cost (ray a b h x) P =
      factor h (skew a b x) * (min (levels a x.1) (levels b x.2) - rect P x) +
      max 0 (h - |skew a b x|) * |skew a b x| := by
  rw [cost_ray, hp.2.1, hp.2.2]
  rcases le_total (levels a x.1) (levels b x.2) with hl | hl
  · have hn : skew a b x ≤ 0 := sub_nonpos.mpr hl
    rw [min_eq_left hl, factor, abs_of_nonpos hn, ramp, ramp, max_eq_left hn,
        sub_zero, max_eq_right hh, max_eq_right (neg_nonneg.mpr hn)]
    unfold skew
    ring
  · have hn : 0 ≤ skew a b x := sub_nonneg.mpr hl
    rw [min_eq_right hl, factor, abs_of_nonneg hn, ramp, ramp, max_eq_right hn,
        max_eq_left (neg_nonpos.mpr hn), sub_zero, max_eq_right hh]
    unfold skew
    ring

theorem signal_cost (hh : 0 ≤ h) (hp : Plan a b P) (w : Cut n m → ℝ) :
    cost (signal a b h w) P = ∑ x, w x *
      (factor h (skew a b x) * (min (levels a x.1) (levels b x.2) - rect P x) +
       max 0 (h - |skew a b x|) * |skew a b x|) := by
  simp only [← ray_identity hh hp]
  unfold cost signal
  simp only [sum_mul, mul_assoc, mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm]

theorem signal_bounds (hb : Balanced a b) (ha : Admissible a b h) (hs : Separated a b h)
    (hc : IsMonge C) (hp : Plan a b P) :
    h * (cost C P - cost C (north a b)) ≤ cost (signal a b h (bend C)) P ∧
    cost (signal a b h (bend C)) P ≤ 2*h * (cost C P - cost C (north a b)) := by
  have hgap (x : Cut n m) : rect (north a b) x = min (levels a x.1) (levels b x.2) := by
    unfold rect
    rw [cdf_north hb (by omega) (by omega)]
    rfl
  have hn (x : Cut n m) : 0 ≤ min (levels a x.1) (levels b x.2) - rect P x := by
    unfold rect levels
    exact sub_nonneg.mpr (cdf_le hp (by omega) (by omega))
  have hzero (x : Cut n m) : max 0 (h - |skew a b x|) * |skew a b x| = 0 := by
    rcases hs x with he | he
    · simp [he]
    · rw [max_eq_left (sub_nonpos.mpr he),zero_mul]
  rw [signal_cost ha.1.le hp, cost_gap C hp (north_plan hb)]
  simp only [hgap,hzero,add_zero,mul_sum]
  constructor
  · apply sum_le_sum
    intro x _
    rw [mul_left_comm h]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (factor_bounds ha.1.le _).1 (hn x)) (hc x)
  · apply sum_le_sum
    intro x _
    rw [mul_left_comm (2*h)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (factor_bounds ha.1.le _).2 (hn x)) (hc x)

theorem signal_nonneg (hb : Balanced a b) (ha : Admissible a b h) (hc : IsMonge C)
    (i : Axis n) (j : Axis m) : 0 ≤ signal a b h (bend C) i j := by
  obtain ⟨Q,hq,_,he⟩ := (signal_exact hb ha hc i j).1
  rw [← he]
  exact sub_nonneg.mpr ((north_optimal hb hc).2 Q hq)

theorem face_iff (hb : Balanced a b) (ha : Admissible a b h) (hs : Separated a b h)
    (hc : IsMonge C) (hp : Plan a b P) :
    Optimal a b C P ↔ ∀ i j, 0 < P i j → signal a b h (bend C) i j = 0 := by
  obtain ⟨hl,hu⟩ := signal_bounds hb ha hs hc hp
  have hne (i : Axis n) (j : Axis m) : 0 ≤ signal a b h (bend C) i j * P i j :=
    mul_nonneg (signal_nonneg hb ha hc i j) (hp.1 i j)
  have hpos (i : Axis n) : 0 ≤ ∑ j, signal a b h (bend C) i j * P i j :=
    sum_nonneg fun j _ => hne i j
  rw [optimal_iff hb hc hp]
  constructor
  · intro he i j hij
    rw [he, sub_self, mul_zero] at hu
    have hz := le_antisymm hu (sum_nonneg fun k _ => hpos k)
    have hrow := (sum_eq_zero_iff_of_nonneg (fun k _ => hpos k)).mp hz i (mem_univ i)
    have hcell := (sum_eq_zero_iff_of_nonneg (fun l _ => hne i l)).mp hrow j (mem_univ j)
    exact (mul_eq_zero.mp hcell).resolve_right hij.ne'
  · intro ht
    have hz : cost (signal a b h (bend C)) P = 0 := by
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro j _
      rcases (hp.1 i j).eq_or_lt with he | he
      · rw [← he,mul_zero]
      · rw [ht i j he,zero_mul]
    rw [hz] at hl
    exact le_antisymm (le_of_not_gt fun hgt => hl.not_gt (mul_pos ha.1 (sub_pos.mpr hgt)))
      ((north_optimal hb hc).2 P hp)

theorem active_atom (hb : Balanced a b) (ha : Admissible a b h) (hs : Separated a b h)
    (hc : IsMonge C) (i : Axis n) (j : Axis m) :
    (∃ P, Optimal a b C P ∧ 0 < P i j) ↔ signal a b h (bend C) i j = 0 := by
  constructor
  · rintro ⟨P,hp,hij⟩
    exact (face_iff hb ha hs hc hp.1).mp hp i j hij
  · intro he
    obtain ⟨P,hp,hij,hv⟩ := (signal_exact hb ha hc i j).1
    exact ⟨P, (optimal_iff hb hc hp).mpr (sub_eq_zero.mp (hv.trans he)), ha.1.trans_le hij⟩

theorem face_order (hb : Balanced a b) (ha : Admissible a b h) (hs : Separated a b h)
    (hc : IsMonge C) (hd : IsMonge D) :
    (∀ P, Optimal a b C P → Optimal a b D P) ↔
      ∀ i j, signal a b h (bend C) i j = 0 → signal a b h (bend D) i j = 0 := by
  constructor
  · intro ht i j he
    obtain ⟨P,hp,hij⟩ := (active_atom hb ha hs hc i j).mpr he
    exact (active_atom hb ha hs hd i j).mp ⟨P,ht P hp,hij⟩
  · intro ht P hp
    exact (face_iff hb ha hs hd hp.1).mpr fun i j hij =>
      ht i j ((face_iff hb ha hs hc hp.1).mp hp i j hij)

end Monge
