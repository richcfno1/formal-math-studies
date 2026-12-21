import Innovation

/-! # Conditional means of the hit signs on finite prefix classes -/

namespace BlockBound
open Finset
noncomputable section
variable {Ω I : Type} [Fintype Ω] [LinearOrder I]

def past (S : Ω → Finset I) (i : I) (x : Ω) : Finset I :=
  (S x).filter fun j => j < i

def predict (S : Ω → Finset I) (i : I) (x : Ω) : ℝ :=
  (∑ y ∈ univ.filter (fun y => past S i y = past S i x), signBit S y i) /
    count (past S i) (past S i x)

def noise (S : Ω → Finset I) (i : I) (x : Ω) : ℝ :=
  signBit S x i - predict S i x

def variance (S : Ω → Finset I) (i : I) : ℝ :=
  mean fun x => (noise S i x)^2

def coeff (S : Ω → Finset I) (x : Ω) (i : I) : ℝ :=
  noise S i x / (1 + variance S i)

def PastFn (S : Ω → Finset I) (i : I) (f : Ω → ℝ) : Prop :=
  ∀ x y, past S i x = past S i y → f x = f y

theorem predict_past (S : Ω → Finset I) (i : I) : PastFn S i (predict S i) := by
  intro x y h
  unfold predict
  rw [h]

omit [Fintype Ω] in
theorem earlier_sign (S : Ω → Finset I) {i j : I} (h : j < i) :
    PastFn S i (fun x => signBit S x j) := by
  intro x y he
  have hm : j ∈ S x ↔ j ∈ S y := by
    simpa [past, h] using (show j ∈ past S i x ↔ j ∈ past S i y by rw [he])
  simp only [signBit,absent,hm]

theorem earlier_coeff (S : Ω → Finset I) {i j : I} (h : j < i) :
    PastFn S i (fun x => coeff S x j) := by
  intro x y he
  have h' : past S j x = past S j y := by
    ext a
    by_cases ha : a < j
    · simpa [past,ha,ha.trans h] using (show a ∈ past S i x ↔ a ∈ past S i y by rw [he])
    simp [past,ha]
  have ee : signBit S x j = signBit S y j := earlier_sign S h x y he
  simp only [coeff, noise, ee, predict_past S j x y h']

theorem noise_zero (S : Ω → Finset I) (i : I) (f : Ω → ℝ) (hf : PastFn S i f) :
    mean (fun x => f x * noise S i x) = 0 := by
  have cancel (x : Ω) :
      (∑ y ∈ univ.filter (fun y => past S i y = past S i x), f y * noise S i y) = 0 := by
    let s := univ.filter fun y => past S i y = past S i x
    have pos : (s.card : ℝ) ≠ 0 :=
      by
        have h : s.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
        exact (Nat.cast_pos.mpr (card_pos.mpr h)).ne'
    calc
      _ = ∑ y ∈ s, f x * (signBit S y i - predict S i x) := by
        apply sum_congr rfl
        intro y hy
        have eq : past S i y = past S i x := (mem_filter.mp hy).2
        rw [noise,hf _ _ eq,predict_past S i _ _ eq]
      _ = 0 := by
        rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
        change f x * ((∑ y ∈ s, signBit S y i) -
          s.card * ((∑ y ∈ s, signBit S y i) / s.card)) = 0
        rw [mul_div_cancel₀ _ pos, sub_self, mul_zero]
  unfold mean
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image (past S i)) (g := past S i)
    (fun x hx => mem_image_of_mem (past S i) hx)]
  have zero : (∑ a ∈ univ.image (past S i),
      ∑ y ∈ univ.filter (fun y => past S i y = a), f y * noise S i y) = 0 := by
    apply sum_eq_zero
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact cancel x
  rw [zero, zero_div]

theorem var_pos (S : Ω → Finset I) (i : I) : 0 < 1 + variance S i :=
  add_pos_of_pos_of_nonneg one_pos (mean_nonnegative fun _ => sq_nonneg _)

theorem coeff_zero (S : Ω → Finset I) (i : I) (f : Ω → ℝ) (hf : PastFn S i f) :
    mean (fun x => f x * coeff S x i) = 0 := by
  have hh := noise_zero S i f hf
  simp only [mean,coeff, ← mul_div_assoc, ← sum_div] at hh ⊢
  rw [div_right_comm,hh,zero_div]

end
end BlockBound
