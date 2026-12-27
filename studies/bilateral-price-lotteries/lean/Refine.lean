import Angles

/-! An additive eight random outcomes suffice to enforce every
three-edge obstruction, without spoiling the angular constraints. -/

namespace Trade
open Finset
noncomputable section

variable {m n i j k : ℕ} {p q : ℕ → ℝ} {R : ℝ}
open Real

def index (q : ℕ → ℝ) (i : ℕ) : ℕ := i + ⌊8 * q i⌋₊

theorem index_zero (hq : Grid m q) : index q 0 = 0 := by simp [index,hq.zero]

theorem index_end (hq : Grid m q) : index q m = m+8 := by simp [index,hq.one]

theorem index_strict (hq : Grid m q) (hij : i < j) (hj : j ≤ m) :
    index q i < index q j :=
  Nat.add_lt_add_of_lt_of_le hij (Nat.floor_mono (mul_le_mul_of_nonneg_left
    (hq.mono hij.le hj) (by norm_num)))

theorem index_step (hq : Grid m q) (hi : i < m) :
    8*(q (i+1)-q i) ≤ (index q (i+1) : ℝ) - index q i := by
  have hg := mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (hq.nonneg hi.le)
  unfold index
  push_cast
  linarith [Nat.floor_le hg, Nat.lt_floor_add_one (8*q (i+1))]

def Segment (m : ℕ) (q : ℕ → ℝ) (j i : ℕ) : Prop :=
  i < m ∧ index q i ≤ j ∧ j ≤ index q (i+1)

theorem index_cover (hq : Grid m q) (hj : j < m+8) :
    ∃ i < m, index q i ≤ j ∧ j+1 ≤ index q (i+1) := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image ((range (m+1)).filter fun t => index q t ≤ j) id
    ⟨0,mem_filter.mpr ⟨by simp,by rw [index_zero hq];omega⟩⟩
  obtain ⟨hi,hle⟩ := mem_filter.mp hi
  rw [mem_range] at hi
  have hlt : i < m := by
    have := index_end hq
    by_contra! he
    rw [show i=m by omega,this] at hle
    omega
  refine ⟨i,hlt,hle,?_⟩
  by_contra! hn
  have : i+1 ≤ i := hmax (i+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩)
  omega

def part (q : ℕ → ℝ) (j i : ℕ) : ℝ :=
  min (q (i+1)) (q i + ((j:ℝ) - index q i)/8)

theorem part_left (hq : Grid m q) (hi : i < m) :
    part q (index q i) i = q i := by
  rw [part, sub_self,zero_div,add_zero,min_eq_right (hq.mono (Nat.le_succ i) hi)]

theorem part_right (hq : Grid m q) (hi : i < m) :
    part q (index q (i+1)) i = q (i+1) :=
  min_eq_left (by linarith [index_step hq hi])

theorem segment_match (hq : Grid m q) (si : Segment m q j i) (sk : Segment m q j k)
    (hik : i < k) : part q j i = part q j k := by
  have hk := sk.1
  have e : k = i+1 := by
    by_contra! he
    have := index_strict hq (show i+1 < k by omega) hk.le
    exact (not_lt.mpr (sk.2.1.trans si.2.2)) this
  subst k
  rw [le_antisymm si.2.2 sk.2.1, part_right hq si.1,part_left hq sk.1]

def refineLaw (m : ℕ) (q : ℕ → ℝ) (j : ℕ) : ℝ := by
  classical
  exact if h : ∃ i, Segment m q j i then part q j h.choose else 0

theorem refine_eq (hq : Grid m q) (hs : Segment m q j i) :
    refineLaw m q j = part q j i := by
  have he : ∃ i, Segment m q j i := ⟨i,hs⟩
  rw [refineLaw,dite_eq_left he]
  rcases lt_trichotomy he.choose i with h|h|h
  · exact segment_match hq he.choose_spec hs h
  · rw [h]
  exact (segment_match hq hs he.choose_spec h).symm

theorem refine_anchor (hq : Grid m q) (hi : i ≤ m) :
    refineLaw m q (index q i) = q i := by
  rcases hi.eq_or_lt with h|h
  · have hm := hq.pos
    have he : i-1+1 = i := by omega
    have hs : Segment m q (index q i) (i-1) := ⟨by omega,
      (index_strict hq (by omega : i-1 < i) hi).le,by rw [he]⟩
    rw [refine_eq hq hs]
    simpa only [he] using part_right hq hs.1
  have hs : Segment m q (index q i) i := ⟨h,le_rfl,
    (index_strict hq (Nat.lt_succ_self _) h).le⟩
  rw [refine_eq hq hs,part_left hq h]

theorem refine_step (hq : Grid m q) (hj : j < m+8) :
    ∃ i < m, q i ≤ refineLaw m q j ∧ refineLaw m q j ≤ refineLaw m q (j+1) ∧
      refineLaw m q (j+1) ≤ q (i+1) ∧ refineLaw m q (j+1) - refineLaw m q j ≤ 1/8 := by
  obtain ⟨i,hi,hl,hu⟩ := index_cover hq hj
  refine ⟨i,hi,?_⟩
  rw [refine_eq hq (show Segment m q j i from ⟨hi,hl,by omega⟩),
    refine_eq hq (show Segment m q (j+1) i from ⟨hi,by omega,hu⟩),part,part,Nat.cast_add_one]
  have hle : (index q i : ℝ) ≤ j := by exact_mod_cast hl
  refine ⟨le_min (hq.mono (Nat.le_succ _) hi) (by linarith),
    min_le_min le_rfl (by linarith),min_le_left _ _,?_⟩
  rw [sub_le_iff_le_add,add_min]
  exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))

theorem refine_grid (hq : Grid m q) :
    Grid (m+8) (refineLaw m q) ∧ Light (m+8) (refineLaw m q) := by
  refine ⟨⟨?_,?_,?_⟩,fun j hj => ?_⟩
  · simpa only [index_zero hq,hq.zero] using refine_anchor hq (Nat.zero_le _)
  · simpa only [index_end hq,hq.one] using refine_anchor hq le_rfl
  · intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      obtain ⟨_,_,_,hh,_⟩ := refine_step hq hj
      exact (ih (by omega)).trans hh
  obtain ⟨_,_,_,_,_,h⟩ := refine_step hq hj
  exact h

theorem refine_two (hq : Grid m q) {t : ℝ} (ht : 0 < t) (h : Two m q (level t)) :
    Two (m+8) (refineLaw m q) (level t) := by
  intro j hj
  obtain ⟨i,hi,h1,h2,h3,_⟩ := refine_step hq hj
  have old := (angle_step ht (hq.mono (Nat.le_succ _) hi)).mp (h i hi)
  exact (angle_step ht h2).mpr ((sub_le_sub ((angle_mono ht).monotone h3)
    ((angle_mono ht).monotone h1)).trans old)

theorem refine_design (hm : 0 < m) :
    Grid (m+8) (refineLaw m (angular m)) ∧ Design (m+8) (refineLaw m (angular m)) (barrier m) := by
  obtain ⟨h1,h2⟩ := refine_grid (angular_grid hm)
  refine ⟨h1,(light_design h1 h2 (barrier_bounds hm).1.le).mpr ?_⟩
  exact refine_two (angular_grid hm) (half_tan_pos hm) (angular_two hm)

end
end Trade
