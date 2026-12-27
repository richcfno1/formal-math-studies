import Asymptotic

/-! A summed deviation controls both objectives at the singular endpoint. -/
noncomputable section
namespace Layer

def baseline := (2*s-3)/3
def reverseSlope := (7*s-12)/3
def ratio := 2*s-3

theorem base_pos : 0 < baseline := by unfold baseline;linarith [root_lo]

theorem reverseSlope_range : 0 < reverseSlope ∧ reverseSlope*(s+3) ≤ 1 := by
  have hs : 12/7 < s := by nlinarith [root_lo,root_sq]
  unfold reverseSlope
  constructor <;> nlinarith [root_sq,root_hi]

def strainRev (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | b::L => strainRev f L + b * f (b - s * L.sum)

def strain (f : ℝ → ℝ) (l : List ℝ) := strainRev f l.reverse

def deviation (l : List ℝ) := strain (fun x => |x|) l
def damage (l : List ℝ) := strain (fun x => x^2) l

theorem strain_step (f : ℝ → ℝ) (l : List ℝ) (b : ℝ) :
    strain f (l ++ [b]) = strain f l + b * f (b - s*l.sum) := by
  simp [strain,strainRev]

theorem value_step (t : ℝ) (l : List ℝ) (b : ℝ) :
    value t (l ++ [b]) = value t l + l.sum*b^2 + t*sq l*b := by
  simp [value_append,value,sq]

theorem base_defect (l : List ℝ) :
    baseline*l.sum^3 - value 0 l = baseline*damage l := by
  induction l using List.reverseRecOn with
  | nil => simp [value,damage,strain,strainRev]
  | append_singleton l b ih =>
    unfold damage at *
    rw [strain_step,value_step]
    simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    unfold baseline at *
    linear_combination ih + (-2*l.sum^2*b*s/3 + l.sum^2*b + 4*l.sum*b^2/3) * root_sq

theorem strain_nn (l : List ℝ) (hl : Good l) :
    0 ≤ deviation l ∧ 0 ≤ damage l ∧ deviation l ^ 2 ≤ l.sum * damage l := by
  induction l using List.reverseRecOn with
  | nil => simp [deviation,damage,strain,strainRev]
  | append_singleton l b ih =>
    simp only [Good,List.forall_mem_append,List.forall_mem_cons] at hl
    obtain ⟨ht,hd,hc⟩ := ih hl.1
    have hp := mass_nn (l := l) hl.1
    have hb := hl.2.1
    let e := b-s*l.sum
    have he : 0 ≤ damage l - 2 * deviation l * |e| + l.sum*e^2 := by
      rcases hp.eq_or_lt with h|h
      · have hz : deviation l = 0 := by rw [← h] at hc;nlinarith
        simpa [hz,← h] using hd
      · apply nonneg_of_mul_nonneg_left _ h
        have hsq := sq_nonneg (deviation l-l.sum*|e|)
        rw [sub_sq,mul_pow,sq_abs] at hsq
        nlinarith
    unfold deviation damage
    rw [strain_step,strain_step]
    simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    change 0 ≤ deviation l + b*|e| ∧ 0 ≤ damage l + b*e^2 ∧
      (deviation l+b*|e|)^2 ≤ (l.sum+b)*(damage l+b*e^2)
    refine ⟨add_nonneg ht (by positivity),add_nonneg hd (by positivity),?_⟩
    rw [add_sq,mul_pow,sq_abs]
    linarith only [hc,mul_nonneg hb.le he]

theorem square_deviation (l : List ℝ) (hl : Good l) :
    |ratio*l.sum^2 - sq l| ≤ deviation l := by
  induction l using List.reverseRecOn with
  | nil => simp [sq,deviation,strain,strainRev]
  | append_singleton l b ih =>
    simp only [Good,List.forall_mem_append,List.forall_mem_cons] at hl
    have hb := hl.2.1
    have he : ratio*(l.sum+b)^2 - (sq l + b^2) =
        (ratio*l.sum^2 - sq l) - (1-ratio)*b*(b-s*l.sum) := by
      unfold ratio
      linear_combination 2*l.sum*b * root_sq
    rw [sq_append]
    simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero,sq]
    rw [he]
    apply le_trans (abs_sub _ _)
    unfold deviation
    rw [strain_step]
    apply add_le_add (ih hl.1)
    have hn : 0 ≤ 1-ratio := by unfold ratio;linarith [root_hi]
    rw [abs_mul,abs_of_nonneg (mul_nonneg hn hb.le)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact mul_le_of_le_one_left hb.le (by unfold ratio;linarith [root_lo])

def reverseValue (l : List ℝ) := value 1 l - value 0 l

theorem decomposition (l : List ℝ) (t : ℝ) :
    value t l = value 0 l + t*reverseValue l := by
  unfold reverseValue
  induction l with
  | nil => simp [value]
  | cons a l ih =>
    simp only [value,ih]
    ring

theorem reverse_deviation (l : List ℝ) (hl : Good l) :
    |reverseSlope*l.sum^3 - reverseValue l| ≤ l.sum*deviation l := by
  induction l using List.reverseRecOn with
  | nil => simp [reverseValue,value]
  | append_singleton l b ih =>
    simp only [Good,List.forall_mem_append,List.forall_mem_cons] at hl
    have hb := hl.2.1
    have hp := mass_nn (l := l) hl.1
    have hh : reverseSlope*(l.sum+b)^3 - reverseValue (l ++ [b]) =
        reverseSlope*l.sum^3 - reverseValue l + b*(ratio*l.sum^2 - sq l) +
        b*reverseSlope*(b+(s+3)*l.sum)*(b-s*l.sum) := by
      unfold reverseValue reverseSlope ratio
      rw [value_step,value_step]
      linear_combination (7*s/3+3)*l.sum^2*b * root_sq
    rw [List.sum_append,List.sum_singleton,hh]
    apply le_trans (abs_add_le _ _)
    have hq : 0 ≤ b*reverseSlope*(b+(s+3)*l.sum) := by
      have hs := reverseSlope_range.1
      have h0 : 0 ≤ s+3 := by linarith [root_lo]
      positivity
    have hq' : b*reverseSlope*(b+(s+3)*l.sum) ≤ (l.sum+b)*b := by
      have he : reverseSlope ≤ 1 := by
        nlinarith [reverseSlope_range.1,reverseSlope_range.2,root_lo]
      linarith [mul_le_mul_of_nonneg_right he (sq_nonneg b),
        mul_le_mul_of_nonneg_right reverseSlope_range.2 (mul_nonneg hp hb.le)]
    apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_mul,abs_of_pos hb,abs_mul,abs_of_nonneg hq]
    unfold deviation
    rw [strain_step]
    change _ ≤ (l.sum+b)*(deviation l + b*|b-s*l.sum|)
    linarith only [ih hl.1,mul_le_mul_of_nonneg_left (square_deviation l hl.1) hb.le,
      mul_le_mul_of_nonneg_right hq' (abs_nonneg (b-s*l.sum))]
end Layer
