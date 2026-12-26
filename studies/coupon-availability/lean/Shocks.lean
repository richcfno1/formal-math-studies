import Diagnosis
import Mathlib.Data.Fintype.Option

/-! Two pools of equally many labels. A common menu contains everything.
Each type in the first pool also appears on its own with probability δ. -/

namespace Coupons
open Finset
noncomputable section

structure Rate (I : Type) [Fintype I] where
  δ : ℝ
  lo : 0 ≤ δ
  hi : Fintype.card I * δ ≤ 1

variable {I : Type} [Fintype I] [Nonempty I] (r : Rate I)

def shocks : Law (Bool × I) (Option I) where
  menu w := match w with
    | none => univ
    | some i => {(true, i)}
  available w := by cases w <;> simp
  prob w := match w with
    | none => 1 - Fintype.card I * r.δ
    | some _ => r.δ
  nonneg w := by
    cases w
    · exact sub_nonneg.mpr r.hi
    · exact r.lo
  total := by simp [Fintype.sum_option]

theorem shock_mean (f : Option I → ℝ) :
    mean (shocks r) f =
      (1 - Fintype.card I * r.δ) * f none + r.δ * ∑ i, f (some i) := by
  simp only [mean, Fintype.sum_option, shocks, mul_sum]

variable [DecidableEq I]

omit [Nonempty I] in
theorem flip_loss (u v : Bool × I) (A : Finset (Bool × I)) :
    (∑ i, if (true,i) ∈ A then (1:ℝ) else 0) ≤
      (∑ i, if (true,i) ∈ flip u v A then (1:ℝ) else 0) + 1 := by
  have h : ∃ j : I, ∀ i, (true,i) ∈ A → (true,i) ∈ flip u v A ∨ i = j := by
    by_cases hu : u ∈ A
    · refine ⟨u.2, ?_⟩
      intro i hi
      by_cases h₁ : (true,i) = u
      · exact Or.inr (congrArg Prod.snd h₁)
      left
      by_cases h₂ : (true,i) = v
      · rw [mem_flip, h₂, Equiv.swap_apply_right]; exact hu
      rw [mem_flip, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      exact hi
    · refine ⟨v.2, ?_⟩
      intro i hi
      by_cases h₂ : (true,i) = v
      · exact Or.inr (congrArg Prod.snd h₂)
      left
      have h₁ : (true,i) ≠ u := fun h => hu (h ▸ hi)
      rw [mem_flip, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      exact hi
  obtain ⟨j, hj⟩ := h
  have he : (∑ i, if i = j then (1:ℝ) else 0) = 1 := by simp
  conv_rhs => arg 2; rw [← he]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h₁ : (true,i) ∈ A
  · rcases hj i h₁ with h₂ | h₂
    · simp only [ite_eq_left h₁, ite_eq_left h₂]
      split <;> norm_num
    · simp only [ite_eq_left h₁, ite_eq_left h₂]
      split <;> norm_num
  · simp only [ite_eq_right h₁]
    split <;> split <;> norm_num

theorem shock_hit (A : Finset (Bool × I)) :
    hit (shocks r) A =
      (1 - Fintype.card I * r.δ) * (if A.Nonempty then 1 else 0) +
      r.δ * ∑ i, if (true,i) ∈ A then 1 else 0 := by
  rw [hit, shock_mean]
  have h (i : I) : win (shocks r) A (some i) = if (true,i) ∈ A then 1 else 0 := by
    by_cases h : (true,i) ∈ A <;> simp [win, shocks, h]
  simp only [h]
  simp [win, shocks]

theorem shock_test : TwoRound (shocks r) r.δ := by
  rw [two_round_iff _ _ r.lo]
  intro u v _ A
  have hf : (flip u v A).Nonempty ↔ A.Nonempty := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨_, (mem_flip u v k A).mp hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨Equiv.swap u v k, by simp [mem_flip, hk]⟩
  simp only [shock_hit, hf]
  linarith only [mul_le_mul_of_nonneg_left (flip_loss u v A) r.lo]

/-- Number of types in one pool seen at least once. -/
def count (b : Bool) (x : Stock (Bool × I)) : ℕ := ∑ i, min (x (b,i)) 1

omit [Nonempty I] [DecidableEq I] in
theorem cap_split (x : Stock (Bool × I)) : cap x 1 = count true x + count false x := by
  simp only [cap, count, Fintype.sum_prod_type, Fintype.sum_bool]

omit [Nonempty I] [DecidableEq I] in
theorem count_le (b : Bool) (x : Stock (Bool × I)) : count b x ≤ cap x 1 := by
  rw [cap_split]
  cases b <;> omega

omit [Nonempty I] [DecidableEq I] in
theorem vacant (b : Bool) (x : Stock (Bool × I)) (hx : cap x 1 < Fintype.card I) :
    ∃ i, x (b,i) = 0 := by
  by_contra hn
  have h (i : I) : min (x (b,i)) 1 = 1 := by
    have h' : x (b,i) ≠ 0 := fun h => hn ⟨i, h⟩
    omega
  have he : count b x = Fintype.card I := by simp [count, h]
  exact hx.not_ge (he ▸ count_le b x)

omit [Nonempty I] in
theorem count_step (b : Bool) (i : I) (x : Stock (Bool × I)) (hx : x (b,i) = 0) :
    count true (takeOne x (b,i)) = count true x + b.toNat := by
  cases b with
  | false => simp [takeOne, count]
  | true =>
    have h (j : I) : min (takeOne x (true,i) (true,j)) 1 =
        min (x (true,j)) 1 + if j = i then 1 else 0 := by
      by_cases hj : j = i
      · subst j; simp [takeOne, hx]
      · simp [takeOne, hj]
    simp [count, h, sum_add_distrib]

/-- On a free choice, prefer a missing label in pool b. -/
def prefer (b : Bool) : Plan (shocks r) where
  pick _ x w := match w with
    | some i => (true,i)
    | none => if h : ∃ i, x (b,i) = 0 then (b, Classical.choose h) else
        firstMin (shocks r) x none
  legal _ x w := by cases w <;> simp [shocks]

omit [DecidableEq I] in
theorem prefer_greedy (b : Bool) : Greedy (prefer r b) := by
  intro w x a i hi
  cases a with
  | some k =>
    have h : i = (true,k) := mem_singleton.mp hi
    rw [h]
    exact le_rfl
  | none =>
    simp only [prefer]
    split
    · exact (Classical.choose_spec ‹∃ j, x (b,j) = 0›).trans_le (Nat.zero_le _)
    · exact (firstMin_spec (shocks r) x none).2 i hi

/-- The repeated-label boundary is absorbing for an all-new target. -/
theorem missed (T n : ℕ) (P : Plan (shocks r)) (x : Stock (Bool × I))
    (h : Record) (w : List (Option I)) (hx : cap x 1 + n < T) :
    play (shocks r) (target _ 1 T) P n x h w = 0 := by
  induction n generalizing x h w with
  | zero => simp [play, target, show ¬T ≤ cap x 1 by omega]
  | succ n ih =>
    rw [play, ← mean_const (shocks r) 0]
    apply congrArg (mean (shocks r))
    funext a
    apply ih
    rw [cap_take]
    split <;> omega

/-- Only the remaining time and the number of seen singleton types matter. -/
def curve (b : Bool) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, k =>
    (1 - Fintype.card I * r.δ) * curve b n (k + b.toNat) +
      ((Fintype.card I : ℝ) - k) * r.δ * curve b n (k+1)

omit [Nonempty I] [DecidableEq I] in
theorem sum_fresh (x : Stock (Bool × I)) (f : I → ℝ) (v : ℝ)
    (h : ∀ i, f i = if x (true,i) = 0 then v else 0) :
    ∑ i, f i = ((Fintype.card I : ℝ) - count true x) * v := by
  have he (i : I) : f i = v - (min (x (true,i)) 1 : ℕ) * v := by
    rw [h]
    by_cases hi : x (true,i) = 0
    · simp [hi]
    · simp [hi, show min (x (true,i)) 1 = 1 by omega]
  simp only [he, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← sum_mul, count, Nat.cast_sum, sub_mul]

omit [DecidableEq I] in
theorem full_pick (b : Bool) (x : Stock (Bool × I)) (hx : cap x 1 < Fintype.card I)
    (w : List (Option I)) :
    ∃ i, (prefer r b).pick w x none = (b,i) ∧ x (b,i) = 0 := by
  have h := vacant b x hx
  exact ⟨Classical.choose h, by simp [prefer, h], Classical.choose_spec h⟩

theorem prefer_curve (b : Bool) (T n : ℕ) (hT : T ≤ Fintype.card I)
    (x : Stock (Bool × I)) (h : Record) (w : List (Option I)) (hx : cap x 1 + n = T) :
    play (shocks r) (target _ 1 T) (prefer r b) n x h w = curve r b n (count true x) := by
  induction n generalizing x h w with
  | zero => simp [play, target, curve, show T ≤ cap x 1 by omega]
  | succ n ih =>
    let F := fun a => play (shocks r) (target _ 1 T) (prefer r b) n
      (takeOne x ((prefer r b).pick w x a)) (cap x :: h) (a :: w)
    have hf : F none = curve r b n (count true x + b.toNat) := by
      obtain ⟨i, hi, hu⟩ := full_pick r b x (by omega) w
      unfold F
      rw [hi, ih _ _ _ (by rw [cap_take, hu, ite_eq_left (by decide : 0 < 1)]; omega),
        count_step b i x hu]
    have hs (i : I) : F (some i) =
        if x (true,i) = 0 then curve r b n (count true x + 1) else 0 := by
      change play (shocks r) _ _ n (takeOne x (true,i)) _ _ = _
      by_cases hi : x (true,i) = 0
      · rw [ite_eq_left hi, ih _ _ _ (by rw [cap_take, hi, ite_eq_left (by decide : 0 < 1)]
                                         omega), count_step true i x hi]
        rfl
      · rw [ite_eq_right hi]
        apply missed
        rw [cap_take]
        split <;> omega
    rw [play]
    change mean (shocks r) F = _
    rw [shock_mean, hf, sum_fresh x _ _ hs, curve]
    ring

omit [Nonempty I] [DecidableEq I] in
theorem curve_nonneg (b : Bool) (n k : ℕ) (hk : k + n ≤ Fintype.card I) :
    0 ≤ curve r b n k := by
  induction n generalizing k with
  | zero => simp [curve]
  | succ n ih =>
    have ht : b.toNat ≤ 1 := by cases b <;> decide
    rw [curve]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr r.hi) (ih _ (by omega)))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) r.lo)
        (ih _ (by omega)))

omit [Nonempty I] [DecidableEq I] in
theorem curve_antitone (b : Bool) (n k l : ℕ) (hkl : k ≤ l) (hl : l + n ≤ Fintype.card I) :
    curve r b n l ≤ curve r b n k := by
  induction n generalizing k l with
  | zero => simp [curve]
  | succ n ih =>
    have ht : b.toNat ≤ 1 := by cases b <;> decide
    rw [curve, curve]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih _ _ (by omega) (by omega))
      (sub_nonneg.mpr r.hi)) ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (Nat.cast_le.mpr hkl) _) r.lo)
      (ih _ _ (by omega) (by omega)) (curve_nonneg r _ _ _ (by omega))
      (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) r.lo)

/-- Among greedy policies, preferring the first pool is worst. Preferring
the second pool maximizes the chance of a perfect run even against all policies. -/
theorem success_interval (T n : ℕ) (hT : T ≤ Fintype.card I)
    (x : Stock (Bool × I)) (h : Record) (w : List (Option I)) (hx : cap x 1 + n = T)
    (P : Plan (shocks r)) :
    (Greedy P → curve r true n (count true x) ≤ play (shocks r) (target _ 1 T) P n x h w) ∧
    play (shocks r) (target _ 1 T) P n x h w ≤ curve r false n (count true x) := by
  induction n generalizing x h w with
  | zero => simp [play, target, curve, show T ≤ cap x 1 by omega]
  | succ n ih =>
    let F := fun a => play (shocks r) (target _ 1 T) P n
      (takeOne x (P.pick w x a)) (cap x :: h) (a :: w)
    let k := count true x
    have hk : k + (n+1) ≤ Fintype.card I := by
      have hle : k ≤ cap x 1 := count_le true x
      omega
    have hit (a : Option I) (b : Bool) (i : I) (hp : P.pick w x a = (b,i))
        (hi : x (b,i) = 0) :
        (Greedy P → curve r true n (k+b.toNat) ≤ F a) ∧ F a ≤ curve r false n (k+b.toNat) := by
      have hs := ih (takeOne x (b,i)) (cap x :: h) (a :: w) (by simp [cap_take, hi]; omega)
      rw [count_step b i x hi] at hs
      unfold F
      rw [hp]
      exact hs
    have hf : (Greedy P → curve r true n (k+1) ≤ F none) ∧ F none ≤ curve r false n k := by
      obtain ⟨⟨b, i⟩, hp⟩ := (show ∃ z, P.pick w x none = z from ⟨_, rfl⟩)
      have ht : b.toNat ≤ 1 := by cases b <;> decide
      constructor
      · intro hg
        obtain ⟨u, hu⟩ := vacant b x (by omega)
        have hmin := hg w x none (b,u) (mem_univ _)
        rw [hp, hu] at hmin
        exact (curve_antitone r true n _ _ (by omega) (by omega)).trans
          ((hit none b i hp (Nat.eq_zero_of_le_zero hmin)).1 hg)
      · by_cases hi : x (b,i) = 0
        · exact (hit none b i hp hi).2.trans
            (curve_antitone r false n _ _ (by omega) (by omega))
        · unfold F
          rw [hp, missed _ _ _ _ _ _ _ (by rw [cap_take]; split <;> omega)]
          exact curve_nonneg r _ _ _ (by omega)
    let B := fun (b : Bool) (i : I) => if x (true,i) = 0 then curve r b n (k+1) else 0
    have hs (i : I) : (Greedy P → B true i ≤ F (some i)) ∧ F (some i) ≤ B false i := by
      have hp : P.pick w x (some i) = (true,i) := mem_singleton.mp (P.legal w x (some i))
      unfold B
      by_cases hi : x (true,i) = 0
      · simp only [ite_eq_left hi]
        exact hit _ _ _ hp hi
      · unfold F
        rw [ite_eq_right hi, ite_eq_right hi, hp,
          missed _ _ _ _ _ _ _ (by rw [cap_take]; split <;> omega)]
        exact ⟨fun _ => le_rfl, le_rfl⟩
    have he (b : Bool) : curve r b (n+1) k =
        (1 - Fintype.card I * r.δ) * curve r b n (k+b.toNat) + r.δ * ∑ i, B b i := by
      rw [sum_fresh x _ (curve r b n (k+1)) (fun i => rfl), curve]
      unfold k
      ring
    rw [play]
    change (Greedy P → curve r true (n+1) k ≤ mean (shocks r) F) ∧
      mean (shocks r) F ≤ curve r false (n+1) k
    rw [shock_mean, he, he]
    constructor
    · intro hg
      exact add_le_add (mul_le_mul_of_nonneg_left (hf.1 hg) (sub_nonneg.mpr r.hi))
        (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hs i).1 hg) r.lo)
    · exact add_le_add (mul_le_mul_of_nonneg_left hf.2 (sub_nonneg.mpr r.hi))
        (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hs i).2) r.lo)

end
end Coupons
