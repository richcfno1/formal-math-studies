import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A fractional matching theorem for strict levels with ties. -/
open Finset
noncomputable section
namespace Patch
variable {I : Type*} [Fintype I]

def Above (x a : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if t < x i then a i else 0

def Required (x b : I → ℝ) (s : Finset I) (t : ℝ) : ℝ :=
  ∑ j ∈ s, if t ≤ x j then b j else 0

structure Plan (x a b : I → ℝ) (q : I → I → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ q i j
  desc : ∀ i j, 0 < q i j → x j < x i
  row : ∀ i, ∑ j, q i j = a i
  col : ∀ j, ∑ i, q i j = b j

variable {x a b : I → ℝ}

/-- Serve a highest request proportionally. All lower cuts lose precisely
the amount served. No choice of order between tied requests is required. -/
theorem match_levels [DecidableEq I] (x b : I → ℝ) (s : Finset I)
    (hb : ∀ j ∈ s, 0 < b j) (ha : ∀ i, 0 ≤ a i)
    (ht : ∑ i, a i = ∑ j ∈ s, b j)
    (hc : ∀ t, Required x b s t ≤ Above x a t) :
    ∃ q, Plan x a (fun i => if i ∈ s then b i else 0) q := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      simp only [sum_empty] at ht
      have he := (sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp ht
      refine ⟨fun _ _ => 0, fun _ _ => le_rfl, ?_, ?_, ?_⟩
      · simp
      · intro i
        simp [he i (mem_univ i)]
      · simp
    obtain ⟨k,hk,high⟩ := s.exists_max_image x h
    have bk := hb k hk
    have enough : b k ≤ Above x a (x k) := by
      apply le_trans _ (hc (x k))
      unfold Required
      calc
        b k = (if x k ≤ x k then b k else 0) := by simp
        _ ≤ _ := single_le_sum (f := fun j => if x k ≤ x j then b j else 0)
          (fun j hj => by split <;> [exact (hb j hj).le; exact le_rfl]) hk
    let r := b k / Above x a (x k)
    have pos := lt_of_lt_of_le bk enough
    have r0 : 0 ≤ r := (div_pos bk pos).le
    have r1 : r ≤ 1 := (div_le_one pos).mpr enough
    let u := fun i => (if x k < x i then a i else 0) * r
    have u0 : ∀ i, 0 ≤ u i := by
      intro i
      unfold u
      split <;> simp [mul_nonneg (ha i) r0]
    have hu : ∀ i, u i ≤ a i := by
      intro i
      unfold u
      split
      · exact mul_le_of_le_one_right (ha i) r1
      · simpa using ha i
    have us : ∑ i, u i = b k := by
      unfold u
      rw [← sum_mul]
      exact mul_div_cancel₀ _ pos.ne'
    let a' := fun i => a i - u i
    have ha' : ∀ i, 0 ≤ a' i := fun i => sub_nonneg.mpr (hu i)
    have ht' : ∑ i, a' i = ∑ j ∈ s.erase k, b j := by
      unfold a'
      rw [sum_sub_distrib, ht, us, ← sum_erase_add s b hk, add_sub_cancel_right]
    have hc' : ∀ t, Required x b (s.erase k) t ≤ Above x a' t := by
      intro t
      by_cases htk : t ≤ x k
      · have hleft : Required x b s t = Required x b (s.erase k) t + b k := by
          unfold Required
          rw [← sum_erase_add s _ hk, ite_eq_left htk]
        have hright : Above x a' t = Above x a t - b k := by
          rw [← us]
          unfold Above
          rw [← sum_sub_distrib]
          apply sum_congr rfl
          intro i _
          by_cases hti : t < x i
          · simp [hti,a']
          · have hki : ¬x k < x i := fun h => hti (htk.trans_lt h)
            simp [hti,u,hki]
        rw [hright, le_sub_iff_add_le, ← hleft]
        exact hc t
      · have hz : Required x b (s.erase k) t = 0 :=
          sum_eq_zero (fun i hi => ite_eq_right (fun h =>
            htk (h.trans (high i (mem_of_mem_erase hi)))))
        rw [hz]
        exact sum_nonneg (fun i _ => by split <;> [exact ha' i; exact le_rfl])
    obtain ⟨q,hq⟩ := ih (s.erase k) (erase_ssubset hk) (fun j hj =>
      hb j (mem_of_mem_erase hj)) ha' ht' hc'
    refine ⟨fun i j => q i j + if j = k then u i else 0, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact add_nonneg (hq.nn i j) (by split <;> [exact u0 i; exact le_rfl])
    · intro i j hp
      by_cases hq' : 0 < q i j
      · exact hq.desc i j hq'
      by_cases hj : j = k
      · subst j
        by_contra hn
        simp [u,hn] at hp
        exact hq' hp
      · simp [hj] at hp
        exact (hq' hp).elim
    · intro i
      rw [sum_add_distrib, hq.row]
      simp [a']
    · intro j
      rw [sum_add_distrib, hq.col, sum_ite_irrel, us]
      by_cases hj : j = k
      · subst j
        simp [hk]
      · simp [hj]

theorem threshold_matching (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ht : ∑ i, a i = ∑ i, b i)
    (hc : ∀ t, Required x b univ t ≤ Above x a t) :
    ∃ q, Plan x a b q := by
  classical
  let s := univ.filter (fun i => 0 < b i)
  have he : (fun i => if i ∈ s then b i else 0) = b := by
    funext i
    by_cases h : 0 < b i
    · simp [s,h]
    · simp [s,(hb i).antisymm (le_of_not_gt h)]
  have ht' : ∑ i, a i = ∑ j ∈ s, b j := by
    rw [ht]
    exact sum_subset (subset_univ s) (fun i _ hn =>
      le_antisymm (le_of_not_gt (fun h => hn (mem_filter.mpr ⟨mem_univ i,h⟩))) (hb i)) |>.symm
  have hc' : ∀ t, Required x b s t ≤ Above x a t := fun t =>
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => by
      split <;> [exact hb i; exact le_rfl])) (hc t)
  obtain ⟨q,hq⟩ := match_levels x b s (fun j hj => (mem_filter.mp hj).2) ha ht' hc'
  rw [he] at hq
  exact ⟨q,hq⟩
end Patch
