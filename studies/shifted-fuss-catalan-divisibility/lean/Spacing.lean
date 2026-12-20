import Clusters

noncomputable section
namespace Ballot
open Finset Filter Topology

open Real
variable {m q p : ℕ}

theorem log_increment {a b u : ℝ} (hb : 0 < b) (ha : 0 < a) (h : a ≤ b + u*b) :
    log a - log b ≤ u := by
  rw [← log_div ha.ne' hb.ne']
  apply (log_le_sub_one_of_pos (div_pos ha hb)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hb]
  linarith only [h]

theorem log_element (hp : p ∈ primes q m) :
    (m:ℝ)^16 ≤ p ∧ (p:ℝ) < ((m:ℝ)+1)^16 := by
  have h := ((mem_primes q).mp hp).1
  exact_mod_cast h

theorem log_near (hm : 0 < m) {A : Cluster q m} (hp : p ∈ A.members) :
    |log p - log A.center| ≤ 1/(m:ℝ)^7 := by
  have h : 0 < (m:ℝ) := by positivity
  have h₁ := (log_element (A.sub hp)).1
  have h₂ := (log_element (A.sub A.has_center)).1
  have h₃ : 0 < (p:ℝ) := lt_of_lt_of_le (by positivity) h₁
  have h₄ : 0 < (A.center:ℝ) := lt_of_lt_of_le (by positivity) h₂
  have ha : (p:ℝ) ≤ A.center + (m:ℝ)^9 ∧
      (A.center:ℝ) ≤ p + (m:ℝ)^9 := by exact_mod_cast A.near _ hp
  have hu (x : ℝ) (hx : (m:ℝ)^16 ≤ x) : (m:ℝ)^9 ≤ 1/(m:ℝ)^7 * x := by
    calc
      _ = 1/(m:ℝ)^7 * (m:ℝ)^16 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  apply abs_sub_le_iff.mpr
  exact ⟨log_increment h₄ h₃ (ha.1.trans (add_le_add_right (hu _ h₂) _)),
    log_increment h₃ h₄ (ha.2.trans (add_le_add_right (hu _ h₁) _))⟩

theorem log_spacing (hm : 0 < m) {A B : Cluster q m}
    (he : A.center + m^12 ≤ B.center) :
    1/(65536*(m:ℝ)^4) ≤ log B.center - log A.center ∧
      log B.center - log A.center ≤ 16/(m:ℝ) := by
  have h : 0 < (m:ℝ) := by positivity
  have h₁ := (log_element (A.sub A.has_center)).1
  have h₂ := log_element (B.sub B.has_center)
  have h₃ : 0 < (A.center:ℝ) := lt_of_lt_of_le (by positivity) h₁
  have h₄ : 0 < (B.center:ℝ) := lt_of_lt_of_le (by positivity) h₂.1
  constructor
  · have he' : (A.center:ℝ) + (m:ℝ)^12 ≤ B.center := by exact_mod_cast he
    have hc : (B.center:ℝ) < 65536*(m:ℝ)^16 := by
      exact_mod_cast coarse_bound hm (B.sub B.has_center)
    have hd : 1/(65536*(m:ℝ)^4) * B.center ≤ (m:ℝ)^12 := by
      calc
        _ ≤ 1/(65536*(m:ℝ)^4) * (65536*(m:ℝ)^16) :=
          mul_le_mul_of_nonneg_left hc.le (by positivity)
        _ = _ := by field_simp
    have hg := log_increment h₄ h₃ (u:=-(1/(65536*(m:ℝ)^4))) (by linarith)
    linarith only [hg]
  · have hx := log_le_log (by positivity : 0 < (m:ℝ)^16) h₁
    have hy := log_le_log h₄ h₂.2.le
    rw [log_pow] at hx hy
    have hz := log_increment h (by positivity : 0 < (m:ℝ)+1)
      (u:=1/(m:ℝ)) (by rw [one_div,inv_mul_cancel₀ h.ne'])
    norm_num at hx hy
    rw [show 16/(m:ℝ) = 16*(1/(m:ℝ)) by ring]
    linarith only [hx,hy,hz]

theorem counts {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) (hδ : 0 < δ)
    (hl : x+y+2*δ ≤ (m:ℝ)^5*δ) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i ≤ m^5 ∧ j ≤ m^5 ∧ Odd (i+j) ∧
      |i*δ-x| ≤ 2*δ ∧ |j*δ-y| ≤ 2*δ := by
  let a := ⌊x/(2*δ)⌋₊
  let b := ⌊y/(2*δ)⌋₊
  have hd : 0 < 2*δ := by positivity
  have hx₀ := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx.le hd.le))
  have hx₁ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (x/(2*δ)))
  have hy₀ := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hy.le hd.le))
  have hy₁ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (y/(2*δ)))
  refine ⟨2*a+2,2*b+1,by omega,by omega,?_,?_,⟨a+b+1,by omega⟩,?_,?_⟩
  · suffices (↑(2*a+2:ℕ):ℝ) ≤ (m:ℝ)^5 by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hδ
    push_cast
    unfold a
    linarith
  · suffices (↑(2*b+1:ℕ):ℝ) ≤ (m:ℝ)^5 by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hδ
    push_cast
    unfold b
    linarith
  · unfold a
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · unfold b
    push_cast
    rw [abs_le]
    constructor <;> linarith

end Ballot
