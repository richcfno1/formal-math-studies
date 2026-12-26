import Coding

/-!
# Sharpness and large fibres

Infinite coding uses a uniform contraction argument. The finite version
terminates at a fixed normalized two-length system.
-/

noncomputable section
namespace Renewal
variable {q : ℝ}

theorem contraction {r K : ℝ} (hr : 0 < r) (hr1 : r < 1) (hk : 0 < K)
    (f : Mask → ℝ) (hf : ∀ a, |f a| ≤ K) (he : ∀ a, f a = r * f (rest a 1)) (a : Mask) :
    f a = 0 := by
  have hpow (n : ℕ) : f a = r^n * f (rest a n) := by
    induction n with
    | zero => rw [pow_zero,one_mul,rest_zero]
    | succ n ih => rw [ih,he (rest a n),rest_add,pow_succ,mul_assoc]
  by_contra hn
  obtain ⟨n,h⟩ := exists_pow_lt_of_lt_one (div_pos (abs_pos.mpr hn) hk) hr1
  rw [lt_div_iff₀ hk, hpow n, abs_mul, abs_of_pos (pow_pos hr _)] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left (hf _) (pow_nonneg hr.le _))

theorem encode_normal (h : Plastic q) (a : Mask) : Normal q (encode a) := by
  let f := fun w => moment q (encode w) 0 - 1
  have hf : ∀ w, |f w| ≤ moment q full 0 + 1 := by
    intro w
    rw [abs_le]
    unfold f
    constructor <;> linarith only [moment_nonneg h (encode w) 0,
      moment_nonneg h full 0, moment_le_full h (encode w) 0]
  have he : ∀ w, f w = q^15 * f (rest w 1) := by
    intro w
    unfold f
    rw [encode_step w, join_mass h]
    ring
  exact sub_eq_zero.mp (contraction (pow_pos h.1 15)
    (pow_lt_one₀ h.1.le (plastic_lt h) (by decide))
    (add_pos_of_nonneg_of_pos (moment_nonneg h _ _) zero_lt_one) f hf he a)

theorem encode_mean (h : Plastic q) (a b : Mask) :
    moment q (encode a) 1 = moment q (encode b) 1 := by
  let f := fun w => delta q (encode w) (encode blank) 1
  have hf (w) : |f w| ≤ 1258/100 :=
    (delta_cap h _ _ _).trans (full_caps h).1
  have heq (w) : moment q (encode w) 1 =
      intercept q + q^15 * (moment q (encode (rest w 1)) 1 + 15) := by
    rw [encode_step w, join_mean h _ (encode_normal h _)]
  have he (w) : f w = q^15 * f (rest w 1) := by
    unfold f delta
    have hz := heq blank
    rw [show rest blank 1 = blank from rfl] at hz
    linarith only [heq w,hz]
  have ht (w) := contraction (pow_pos h.1 15)
    (pow_lt_one₀ h.1.le (plastic_lt h) (by decide)) (by norm_num : (0:ℝ) < 1258/100) f hf he w
  exact (sub_eq_zero.mp (ht a)).trans (sub_eq_zero.mp (ht b)).symm

theorem leaf_normal (h : Plastic q) : Normal q leaf := by
  have hr : rest leaf 7 = blank := by
    funext i
    simp [rest,leaf,blank,show 7+i ≠ 1 by omega, show 7+i ≠ 2 by omega]
  rw [Normal,mass_seven h,hr,blank_moment]
  simpa [bit,leaf] using h.2

theorem sample_normal (h : Plastic q) (k : ℕ) (a : Mask) : Normal q (sample k a) := by
  induction k generalizing a with
  | zero => rw [sample_zero]; exact leaf_normal h
  | succ k ih => rw [sample_step]; exact join_normal h _ (ih _)

theorem sample_mean (h : Plastic q) (k : ℕ) (a b : Mask) :
    moment q (sample k a) 1 = moment q (sample k b) 1 := by
  induction k generalizing a b with
  | zero => rw [sample_zero,sample_zero]
  | succ k ih =>
    rw [sample_step,sample_step,join_mean h _ (sample_normal h _ _),
      join_mean h _ (sample_normal h _ _), ih (rest a 1) (rest b 1)]

theorem continuum_fibre (h : Plastic q) :
    ∃ m : ℝ, Function.Injective encode ∧ Function.Injective (fun a => moment q (encode a) 2) ∧
      ∀ a, Normal q (encode a) ∧ moment q (encode a) 1 = m ∧
        ∀ n, ∃ i ≥ n, encode a i = true := by
  refine ⟨moment q (encode blank) 1, encode_injective, ?_,
    fun a => ⟨encode_normal h a,encode_mean h a blank,encode_unbounded a⟩⟩
  intro a b he
  exact encode_injective (identify h (encode_normal h _) (encode_normal h _) (encode_mean h a b) he)

theorem finite_fibre (h : Plastic q) (k : ℕ) :
    ∃ m : ℝ, Function.Injective (generate (k := k)) ∧
      Function.Injective (fun a : Fin k → Bool => moment q (generate a) 2) ∧
      ∀ a : Fin k → Bool, Normal q (generate a) ∧ moment q (generate a) 1 = m ∧
        sizeTo (generate a) (15*k+3) = 5*k+2 ∧ generate a (15*k+2) = true ∧
        ∀ i ≥ 15*k+3, generate a i = false := by
  refine ⟨moment q (sample k blank) 1, generate_injective k, ?_, ?_⟩
  · intro a b he
    exact generate_injective k (identify h (sample_normal h _ _) (sample_normal h _ _)
      (sample_mean h _ _ _) he)
  · intro a
    exact ⟨sample_normal h _ _, sample_mean h _ _ _, sample_size _ _, sample_last _ _⟩

end Renewal
