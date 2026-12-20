import Selection

noncomputable section
namespace Ballot
open Finset Filter Topology

variable {p d b k c n t l : ℕ} {s : Finset ℕ}

def P (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

theorem remainder {x r t d : ℕ} (hr : 0 < r) (h : r < d)
    (he : x + r = t*d) : x % d = d-r := by
  cases t with
  | zero => simp at he;omega
  | succ t =>
    rw [Nat.succ_mul] at he
    rw [show x = d-r+t*d by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]

theorem carry (hb : 0 < b) (hu : n < t*d) (hl : 2*(b*(t*d)) < 2*(b*n)+d) :
    d ≤ n % d + (b*n) % d := by
  have h₁ : n + (t*d - n) = t*d := Nat.add_sub_of_le hu.le
  have h₂ : b*n + b*(t*d-n) = (b*t)*d := by rw [← mul_add,h₁,mul_assoc]
  rw [mul_assoc] at h₂
  have h₃ := Nat.le_mul_of_pos_left (t*d-n) hb
  rw [remainder (by omega) (by omega) h₁,
    remainder (t:=b*t) (r:=b*(t*d-n)) (by omega) (by omega) (by rw [h₂,mul_assoc])]
  omega

theorem prime_divides (hp : p.Prime) (hl : 0 < l)
    (h : p^l ≤ n % p^l + (b*n) % p^l) : p ∣ (b*n+n).choose n := by
  rw [hp.dvd_iff_one_le_factorization (Nat.choose_pos (by omega)).ne',
    Nat.factorization_choose' hp (show Nat.log p (b*n+n) < Nat.log p (b*n+n) + l + 1 by omega)]
  apply card_pos.mpr
  exact ⟨l,mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,by omega⟩,h⟩⟩

theorem region_carry {u j : ℕ} (hb : 0 < b) (he : b*n = c * P s + k)
    (hj : 0 < j) (hju : j ≤ u) (hp : p.Prime) (hl : 0 < s.card)
    (hk : 8*u*k < p) (h : region b c u s p) :
    p ∣ (j*n+n).choose n := by
  obtain ⟨t,ht⟩ := h
  let d := p^s.card
  have hu : 0 < u := hj.trans_le hju
  have hd : 8*u*k < d := hk.trans_le (Nat.le_self_pow hl.ne' p)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have he' : (b:ℝ)*n = c * (P s:ℝ) + k := by exact_mod_cast he
  have hk' : (8:ℝ)*u*k < d := by exact_mod_cast hd
  have hval : value c s p = (c:ℝ)*(P s:ℝ)/d := by
    unfold value P d
    push_cast
    rfl
  rw [hval,abs_lt] at ht
  have h₁ := (lt_div_iff₀ hd').mp (lt_sub_iff_add_lt.mp ht.1)
  have h₂ := (div_lt_iff₀ hd').mp (sub_lt_iff_lt_add.mp ht.2)
  field_simp at h₁ h₂
  have hit : n < t*d := by
    apply (Nat.mul_lt_mul_left (show 0 < u*b by positivity)).mp
    have : (u:ℝ)*b*n < (u:ℝ)*b*(t*(d:ℝ)) := by
      linarith [congrArg ((u:ℝ)*·) he']
    exact_mod_cast this
  have hz : 2*(u*(b*(t*d))) < 2*(u*(b*n))+d := by
    have : (2:ℝ)*(u*(b*(t*(d:ℝ)))) < 2*(u*(b*(n:ℝ))) + d := by
      linarith [congrArg ((u:ℝ)*·) he',show 0 ≤ (u:ℝ)*k by positivity]
    exact_mod_cast this
  apply prime_divides hp hl
  apply carry (t:=t) hj hit
  have h₁' := Nat.mul_le_mul_right (t*d-n) (show j ≤ u*b from
    hju.trans (Nat.le_mul_of_pos_right u hb))
  rw [Nat.mul_sub,Nat.mul_sub,mul_assoc,mul_assoc] at h₁'
  omega

theorem fixed_factor {h : ℕ} (hb : 0 < b) (hc : b*h ∣ n+1) :
    h ∣ (b*n+n).choose n := by
  have h₁ : (b*n+n).choose n * (b*n) = (b*n+n).choose (n+1) * (n+1) := by
    rw [Nat.choose_succ_right_eq,Nat.add_sub_cancel]
  have h₂ : b*h ∣ b*((b*n+n).choose n*n) := by
    rw [mul_left_comm,h₁]
    exact dvd_mul_of_dvd_right hc _
  have h₃ : h ∣ n+1 := dvd_trans (dvd_mul_left _ b) hc
  have h₄ : (n+1).Coprime n := Nat.coprime_self_add_left.mpr (by simp)
  exact (h₄.of_dvd_left h₃).dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hb h₂)

end Ballot
