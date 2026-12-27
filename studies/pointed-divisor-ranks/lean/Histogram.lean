import Reflection
import Classes

/-!
At fixed degree the full score curve encodes the price multiset exactly.
The curvature recovers the interior frequencies. Its continuation past the
last price has a known slope, so the top frequency is recoverable as well.
-/

open Finset
namespace Bundle
variable {V : Type} [Fintype V] {m : ℤ} {D D' : V → ℤ}

def frequency (c : V → ℤ) (s : ℤ) : ℤ := ∑ i, if c i = s then 1 else 0

theorem frequency_sum {c : V → ℤ} (hc : ∀ i, 1 ≤ c i ∧ c i ≤ m) (f : ℤ → ℤ) :
    ∑ s ∈ Icc 1 m, frequency c s * f s = ∑ i, f (c i) := by
  unfold frequency
  simp only [sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [mem_Icc.mpr (hc i)]

theorem score_curvature (m : ℤ) (D : V → ℤ) (s : ℤ) :
    frequency (price m D) s =
      2 * Score m D s - Score m D (s + 1) - Score m D (s - 1) := by
  have he : frequency (price m D) s =
      shortfall (price m D) (s + 1) + shortfall (price m D) (s - 1) -
        2 * shortfall (price m D) s := by
    unfold frequency shortfall
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> omega
  rw [he]
  unfold Score
  ring

theorem score_one (hm : 1 ≤ m) (D : V → ℤ) : Score m D 1 = quota m D := by
  have h : shortfall (price m D) 1 = 0 :=
    sum_eq_zero fun i _ => max_eq_left (sub_nonpos.mpr (price_range hm D i).1)
  rw [Score, h, mul_one, sub_zero]

theorem score_extension (hm : 1 ≤ m) (D : V → ℤ) :
    Score m D (m + 1) = Score m D m + Score m D 1 - Fintype.card V := by
  have he : shortfall (price m D) (m + 1) =
      shortfall (price m D) m + ∑ _ : V, (1 : ℤ) := by
    unfold shortfall
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := price_range hm D i
    omega
  rw [score_one hm]
  simp only [Score, he, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_add]
  omega

/-- Equality of the score curves is equivalent to equality of the price
multisets for two divisors of the same degree. -/
theorem scores_histogram (hm : 1 ≤ m) (hd : degree D = degree D') :
    (∀ t : ℤ, 0 ≤ t → t ≤ m → Score m D t = Score m D' t) ↔
      (∀ s : ℤ, frequency (price m D) s = frequency (price m D') s) := by
  constructor
  · intro h s
    by_cases hs : 1 ≤ s ∧ s ≤ m
    · have he : Score m D (s + 1) = Score m D' (s + 1) := by
        by_cases ht : s = m
        · subst s
          rw [score_extension hm, score_extension hm, h m (by omega) le_rfl,
            h 1 (by omega) hm]
        · exact h _ (by omega) (by omega)
      rw [score_curvature, score_curvature, he, h s (by omega) hs.2,
        h (s - 1) (by omega) (by omega)]
    · refine sum_congr rfl fun i _ => ?_
      have ha : price m D i ≠ s := fun he => hs (he ▸ price_range hm D i)
      have hb : price m D' i ≠ s := fun he => hs (he ▸ price_range hm D' i)
      simp [ha,hb]
  · intro h t _ _
    have he (f : ℤ → ℤ) : ∑ i, f (price m D i) = ∑ i, f (price m D' i) := by
      rw [← frequency_sum (price_range hm D), ← frequency_sum (price_range hm D')]
      simp only [h]
    have hp : degree (price m D) = degree (price m D') := he id
    have hq : quota m D = quota m D' := by
      rw [degree_eq m D, degree_eq m D', hp] at hd
      have hmul : m * (quota m D - 1) = m * (quota m D' - 1) := by omega
      have := mul_left_cancel₀ (by omega : m ≠ 0) hmul
      omega
    have hshort : shortfall (price m D) t = shortfall (price m D') t :=
      he (fun v => max 0 (t - v))
    rw [Score, Score, hq, hshort]

theorem permuted_degree (D : V → ℤ) (e : Equiv.Perm V) : degree (D ∘ e) = degree D :=
  Equiv.sum_comp e D

theorem permuted_rank (hm : 1 ≤ m) (D : V → ℤ) (e : Equiv.Perm V) :
    rankValue m (D ∘ e) = rankValue m D := by
  have he := (scores_histogram hm (permuted_degree D e)).mpr (fun s =>
    Equiv.sum_comp e (fun i => if price m D i = s then (1 : ℤ) else 0))
  obtain ⟨s,hs,hsm,hs'⟩ := rankValue_spec hm (D ∘ e)
  obtain ⟨t,ht,htm,ht'⟩ := rankValue_spec hm D
  rw [he s hs hsm] at hs'
  rw [← he t ht htm] at ht'
  have ha := score_le_rankValue D hs hsm
  have hb := score_le_rankValue (D ∘ e) ht htm
  omega

end Bundle
