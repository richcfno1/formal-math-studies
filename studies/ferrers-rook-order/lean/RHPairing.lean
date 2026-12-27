import RHFactor
import RHSupport
import RHRoots

/-! # A positive second-difference identity for hits -/

namespace Rook
open Finset
noncomputable section
variable {n : ℕ} {b c : Board n}

def second (f : ℕ → ℝ) (i : ℕ) := f (i+2) - 2*f (i+1) + f i

def ConvexCost (f : ℕ → ℝ) := ∀ j, 0 ≤ second f j

theorem test_ext (n : ℕ) (D : (ℕ → ℝ) → ℝ)
    (hlin : ∀ f g a, D (fun i => f i - a * g i) = D f - a * D g)
    (hzero : ∀ f, (∀ i ≤ n, f i = 0) → D f = 0)
    (ht : ∀ t, D (test n t) = 0) (f : ℕ → ℝ) : D f = 0 := by
  suffices ∀ m : ℕ, ∀ g, (∀ i, i+m ≤ n → g i = 0) → D g = 0 from
    this (n+1) f fun i hi => by omega
  intro m
  induction m with
  | zero => exact hzero
  | succ m ih =>
    intro g hg
    by_cases hm : n < m
    · apply ih
      intro i hi
      omega
    let j := n-m
    have he : D (fun i => g i - g j * test n m i) = 0 := by
      apply ih
      intro i hi
      change g i - g j * test n m i = 0
      rcases eq_or_lt_of_le hi with e | l
      · have h : i = j := by unfold j; omega
        rw [test,add_comm,e,Nat.choose_self,Nat.cast_one,mul_one,h,sub_self]
      rw [hg _ l, test, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hlin,ht,mul_zero,sub_zero] at he
    exact he

theorem sub_score (b : Board n) (f g : ℕ → ℝ) (a : ℝ) :
    score b (fun i => f i - a * g i) = score b f - a * score b g := by
  simp only [score,sum_sub_distrib,← mul_sum]

theorem zero_score (b : Board n) {m : ℕ} (h : n ≤ m) (f : ℕ → ℝ)
    (hf : ∀ i ≤ m, f i = 0) : score b f = 0 :=
  sum_eq_zero fun σ _ => hf _ ((hit_bound b σ).trans h)

theorem same_score (hb : Ferrers b) (hc : Ferrers c) (he : roots b = roots c) (f : ℕ → ℝ) :
    score b f = score c f := by
  apply sub_eq_zero.mp
  refine test_ext n (fun g => score b g - score c g) ?_ ?_ ?_ f
  · intro f g a
    rw [sub_score, sub_score]
    ring
  · intro g hg
    rw [zero_score b le_rfl g hg, zero_score c le_rfl g hg,sub_self]
  · intro t
    rw [hit_transform b hb, hit_transform c hc, he, sub_self]

theorem test_second (n t : ℕ) : second (test (n+2) t) = test n t := by
  funext i
  rw [second,test,test,test,test, ← add_assoc t i 1, ← add_assoc t i 2,
    Nat.choose_succ_succ' _ (n+1), Nat.choose_succ_succ' _ (n+1),
    Nat.choose_succ_succ' _ n, Nat.cast_add, Nat.cast_add, Nat.cast_add]
  ring

theorem local_law (B C : Board (n+2)) (W : Board n) (hb : Ferrers B) (hc : Ferrers C)
    (hw : Ferrers W) {x y : ℤ} (he : roots B = x ::ₘ y ::ₘ roots W)
    (he' : roots C = (x+1) ::ₘ (y-1) ::ₘ roots W) (f : ℕ → ℝ) :
    score C f - score B f = ((y:ℝ) - x - 1) * score W (second f) := by
  apply sub_eq_zero.mp
  refine test_ext (n+2) (fun g => score C g - score B g -
    ((y:ℝ) - x - 1) * score W (second g)) ?_ ?_ ?_ f
  · intro f g a
    rw [show second (fun i => f i - a*g i) = fun i => second f i - a*second g i by
          funext i; unfold second; ring, sub_score, sub_score, sub_score]
    ring
  · intro g hg
    rw [zero_score B le_rfl g hg, zero_score C le_rfl g hg,
      zero_score W (le_refl n) (second g) (by
        intro i hi
        rw [second,hg _ (by omega),hg _ (by omega),hg _ (by omega)]
        ring)]
    ring
  · intro t
    rw [hit_transform B hb, hit_transform C hc, test_second, hit_transform W hw, he, he']
    simp only [eval, Multiset.map_cons, Multiset.prod_cons, Int.cast_add, Int.cast_sub, Int.cast_one]
    ring

end
end Rook
