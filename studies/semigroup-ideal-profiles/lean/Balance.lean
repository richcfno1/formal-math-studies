import Omission
import Mathlib.Data.Fintype.Option

namespace IdealWidth
open Finset

variable {ι : Type}

def liftVec (h : ℕ) (k : Vec ι) : Vec (Option ι)
  | none => h
  | some i => k i

def Flat (k : Vec ι) := ∀ i j, k j ≤ k i+1

variable [Fintype ι] [DecidableEq ι] {i j : ι} {k b : Vec ι}

def profile (h : ℕ) (k : Vec ι) := centre (liftVec h k)

omit [DecidableEq ι] in
theorem lift_weight (h : ℕ) (k : Vec ι) : wt (liftVec h k) = h + wt k := by
  simp [wt,Fintype.sum_option,liftVec]

omit [Fintype ι] in
theorem lift_level (h : ℕ) (k : Vec ι) (i j : ι) :
    liftVec h (level k i j) = level (liftVec h k) (some i) (some j) := by
  funext x
  cases x with
  | none => simp [level,put,liftVec]
  | some x =>
    by_cases hx : x = j
    · subst x
      simp [level,put,liftVec]
    by_cases hy : x = i
    · subst x
      simp [level,put,liftVec,hx]
    simp [level,put,liftVec,hx,hy]

theorem level_sum (hi : k i < k j) : wt (level k i j) = wt k := by
  have h : i ≠ j := fun he => by rw [he] at hi; omega
  have := wt_put h k (k i+1) (k j-1)
  unfold level
  omega

theorem profile_step (h : ℕ) (hi : k i < k j) :
    profile h k ≤ profile h (level k i j) ∧ (k i+1 < k j → profile h k < profile h (level k i j)) := by
  have hn : i ≠ j := fun he => by rw [he] at hi; omega
  have hx : some i ≠ some j := by simpa
  have hh : liftVec h k (some i) < liftVec h k (some j) := hi
  unfold profile
  rw [lift_level,level_centre hx hh]
  refine ⟨Nat.le_add_right _ _,?_⟩
  intro hs
  rw [ite_eq_left (show liftVec h k (some i)+1 < liftVec h k (some j) from hs)]
  exact Nat.lt_add_of_pos_right (centre_pos _)

def deficit (b k : Vec ι) : Vec ι := fun u => b u-k u

theorem improve (ha : k i < b i) (hb : b j < k j) :
    wt (deficit b (level k i j)) < wt (deficit b k) := by
  have hn : i ≠ j := fun he => by rw [he] at ha; omega
  refine wt_strict ?_ i ?_
  · intro u
    change b u - level k i j u ≤ b u - k u
    by_cases hu : u = i
    · subst u
      rw [level,put_left hn]
      omega
    by_cases hv : u = j
    · subst u
      rw [level,put_right]
      omega
    rw [level,put_other hu hv]
  · unfold deficit level
    rw [put_left hn]
    omega

omit [DecidableEq ι] in
theorem differences (he : wt k = wt b) (hne : k ≠ b) :
    (∃ i, k i < b i) ∧ (∃ j, b j < k j) := by
  constructor
  · by_contra! h
    exact hne (wt_equal h he.symm).symm
  · by_contra! h
    exact hne (wt_equal h he)

theorem balanced_bound (h : ℕ) (he : wt k = wt b) (hb : Flat b) :
    profile h k ≤ profile h b := by
  induction hn : wt (deficit b k) using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases hz : k = b
    · rw [hz]
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := differences he hz
    have ht : k i < k j := by have := hb j i; omega
    refine (profile_step h ht).1.trans ?_
    exact ih _ ((improve hi hj).trans_eq hn) ((level_sum ht).trans he) rfl

theorem equality_flat (h : ℕ) (he : wt k = wt b) (hb : Flat b)
    (hm : profile h b ≤ profile h k) : Flat k := by
  intro i j
  by_contra! hx
  have hi : k i < k j := by omega
  have := balanced_bound h ((level_sum hi).trans he) hb
  exact (not_lt_of_ge (this.trans hm)) ((profile_step h hi).2 hx)

end IdealWidth
