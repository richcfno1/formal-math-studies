import Certificate

/-!
# Recovering one digit

The only seven-digit pattern left by the four tests forces the
remainder to an endpoint. The next two tails are then identical,
which contradicts the second-moment estimate.
-/

noncomputable section
namespace Renewal
variable {q : ℝ} {a b : Mask}

theorem mass_seven (h : Plastic q) (a : Mask) :
    moment q a 0 = q * bit a 0 + q^2 * bit a 1 + q^3 * bit a 2 + q^4 * bit a 3 +
      q^5 * bit a 4 + q^6 * bit a 5 + q^7 * bit a 6 + q^7 * moment q (rest a 7) 0 := by
  rw [moment_zero_step h, moment_zero_step h, moment_zero_step h, moment_zero_step h,
    moment_zero_step h, moment_zero_step h, moment_zero_step h]
  have hd (w : Mask) (i : ℕ) : bit (rest w i) 0 = bit w i := rfl
  simp only [rest_add, hd, Nat.reduceAdd]
  ring

theorem locked_tails (h : Plastic q) (ha : Reach q (moment q a 0)) (hd : Close q a b)
    (hp : Plus a b 0) : rest a 7 = rest b 7 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := forced_prefix h hd hp
  have he := mass_seven h a
  have hf := mass_seven h b
  simp only [hp.1,h1.2,h2.2,h3.2,h4.1,h5.1,h6.1,mul_one,mul_zero,add_zero] at he
  simp only [hp.2,h1.1,h2.1,h3.1,h4.2,h5.2,h6.2,mul_one,mul_zero,add_zero,zero_add] at hf
  have hA : q + q^5 + q^6 + q^7 = q + q^2 := by
    linear_combination (q^4+q^2) * h.2
  have hB : q^2 + q^3 + q^4 = q + q^2 := by
    linear_combination q * h.2
  have hC : q^7 * (1 + 2*q + q^2) = 1 - q^2 := by
    linear_combination (q^6+q^5+q^3+1) * h.2
  rw [hA] at he
  rw [hB] at hf
  have h7 := pow_pos h.1 7
  have heq : moment q (rest a 7) 0 = moment q (rest b 7) 0 := by
    apply mul_left_cancel₀ h7.ne'
    linarith only [he, hf, sub_eq_zero.mp hd.1]
  rcases no_middle h ha with hlo | hhi
  · have hz : moment q (rest a 7) 0 = 0 := by
      refine le_antisymm ?_ (moment_nonneg h _ _)
      exact nonpos_of_mul_nonpos_right (by linarith only [he,hlo]) h7
    exact (zero_tail h hz).trans (zero_tail h (heq.symm.trans hz)).symm
  · have hm : moment q (rest a 7) 0 = 1 + 2*q + q^2 := by
      refine le_antisymm ((moment_le_full h _ _).trans_eq (full_mass h)) ?_
      apply le_of_mul_le_mul_left _ h7
      linarith only [he,hhi,hC]
    exact (maximal_tail h hm).trans (maximal_tail h (heq.symm.trans hm)).symm

theorem forbidden_prefix (h : Plastic q) (ha : Reach q (moment q a 0))
    (hd : Close q a b) (hp : Plus a b 0) : False := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := forced_prefix h hd hp
  have hs := test_split h a b (-1) (-1)
  have hz : test q (rest a 7) (rest b 7) (-1) (-1) 6 = 0 := by
    simp [locked_tails h ha hd hp, test, delta]
  rw [hz, mul_zero, add_zero, test, hd.1, mul_zero, add_zero] at hs
  norm_num [cut, weight, hp.1,hp.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,
    h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,quad] at hs
  have he : delta q a b 2 = -17 - 4*q + 51*q^2 := by
    linear_combination hs + (49*q^4-13*q^3+38*q^2-5*q-17) * h.2
  have hl := pow_le_pow_left₀ (by norm_num) (plastic_bracket h).1 2
  linarith only [he, hl, (plastic_bracket h).2, (abs_le.mp hd.2.2).2]

theorem decode (h : Plastic q) (ha : Reach q (moment q a 0))
    (hd : Close q a b) : a 0 = b 0 := by
  have hb : Reach q (moment q b 0) := (sub_eq_zero.mp hd.1) ▸ ha
  have hr : Close q b a := by
    simpa only [Close, delta, abs_sub_comm (moment q b 1), abs_sub_comm (moment q b 2),
      sub_eq_zero, eq_comm (a := moment q b 0)] using hd
  cases ea : a 0 <;> cases eb : b 0
  · rfl
  · exact (forbidden_prefix h hb hr (by simp [Plus,bit,ea,eb])).elim
  · exact (forbidden_prefix h ha hd (by simp [Plus,bit,ea,eb])).elim
  rfl

end Renewal
