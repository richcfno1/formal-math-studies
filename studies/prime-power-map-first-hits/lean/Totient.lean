import Count
import Mathlib.Tactic.Ring

namespace PrimeMap
open Finset
variable {d m t r : ℕ}

theorem phi_div (hm : 0 < m) (hd : d ∣ m) :
    m.totient ≤ (m/d).totient * (d+1) := by
  have u := Nat.div_pos (Nat.le_of_dvd hm hd) (Nat.pos_of_dvd_of_pos hd hm)
  have v := Nat.Ico_filter_coprime_le 0 m u.ne'
  rw [Nat.div_div_self hd hm.ne',zero_add] at v
  rw [Nat.totient_eq_card_coprime,range_eq_Ico]
  apply le_trans _ v
  apply card_le_card
  intro x hx
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1,hx.2.of_dvd_left (Nat.div_dvd_of_dvd hd)⟩

theorem band (hm : 0 < m) (ht : 0 < t) (h : ∀ d, 0 < d → d < 2*t → d ∣ m) :
    m.totient ≤ 2 * ∑ d ∈ Ico t (2*t), (m/d).totient := by
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ = ∑ _ ∈ Ico t (2*t), m.totient := by
        simp [show 2*t-t=t by omega]
    _ ≤ ∑ d ∈ Ico t (2*t), (m/d).totient * (2*t) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨a,b⟩ := mem_Ico.mp hd
        exact (phi_div hm (h _ (by omega) b)).trans (Nat.mul_le_mul_left _ b)
    _ = _ := by rw [← sum_mul]; ring

theorem bands (hm : 0 < m) (h : ∀ d, 0 < d → d < 2^r → d ∣ m) :
    r*m.totient ≤ 2 * ∑ d ∈ Ico 1 (2^r), (m/d).totient := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',Nat.succ_mul,← sum_Ico_consecutive _
      (show 1 ≤ (2:ℕ)^r from Nat.succ_le_of_lt (by positivity)) (show 2^r ≤ 2*(2:ℕ)^r by omega),mul_add]
    rw [pow_succ'] at h
    exact Nat.add_le_add (ih (fun d a b => h d a (by omega))) (band (t:=2^r) hm (by positivity) h)

theorem small_phi (r : ℕ) : r*(2^r).factorial.totient ≤ 2*(2^r).factorial := by
  let m := (2^r).factorial
  have hm : 0 < m := Nat.factorial_pos _
  have h : ∀ d, 0 < d → d < 2^r → d ∣ m :=
    fun _ a b => Nat.dvd_factorial a b.le
  refine (bands hm h).trans (Nat.mul_le_mul_left 2 ?_)
  calc
    _ ≤ ∑ d ∈ m.divisors, (m/d).totient := by
      apply sum_le_sum_of_subset
      intro d hd
      obtain ⟨a,b⟩ := mem_Ico.mp hd
      exact Nat.mem_divisors.mpr ⟨h _ a b,hm.ne'⟩
    _ = m := (Nat.sum_div_divisors m Nat.totient).trans (Nat.sum_totient m)

theorem spare (h : 0 < d) : d*((2^(4*d)).factorial.totient + 2^(4*d)) ≤ (2^(4*d)).factorial := by
  have a := small_phi (4*d)
  have b : 2*d*2^(4*d) ≤ (2^(4*d)).factorial := by
    have u : 4*d < 2^(4*d) := Nat.lt_two_pow_self
    generalize 2^(4*d) = t at u ⊢
    cases t with
    | zero => omega
    | succ n =>
      rw [Nat.factorial_succ,mul_comm]
      exact Nat.mul_le_mul_left _ ((show 2*d ≤ n by omega).trans (Nat.self_le_factorial n))
  nlinarith

end PrimeMap
