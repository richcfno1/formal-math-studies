import Mixing

/-! A homogeneous comparison, with strictness for nonuniform profiles. -/
open Finset Real
noncomputable section
namespace RingFlow
variable {ι : Type} [Fintype ι] [Nonempty ι]

variable (P : Profile ι) (B : Rates ι)

def uniform (P : Profile ι) : Profile ι where
  s := P.s
  p _ := 1/(Fintype.card ι:ℝ)
  pos _ := by positivity
  mass := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

theorem flatten : Mixes P (uniform P) (fun _ _ => 1/(Fintype.card ι:ℝ)) := by
  have h : ∑ _i : ι, 1/(Fintype.card ι:ℝ) = 1 := (uniform P).mass
  refine ⟨fun _ _ => by positivity,fun _ => h,fun _ => h,?_⟩
  intro i
  rw [← mul_sum,P.mass,mul_one]
  rfl

def baseline (n A : ℝ) := (1+2/(exp (A/n)-1))/n

theorem uniform_exact {k : ℝ} (hk : 0 < k) :
    frontier (uniform P) k = baseline (Fintype.card ι) (demand (uniform P) k) := by
  let n : ℝ := Fintype.card ι
  let w := root k (1/n)
  have hn : 0 < n := by unfold n;positivity
  have hp : 0 < 1/n := by positivity
  have hw : 0 < w := root_pos hk hp
  have e : demand (uniform P) k / n = log ((1/n+w)/w) := by
    change (∑ _i : ι, log ((1/n+w)/w)) / n = _
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn.ne'
  have hh : frontier (uniform P) k = 1/n+2*w := by
    change ∑ _i : ι, 1/n*span k (1/n) = _
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
    change n*(1/n)*span k (1/n) = _
    rw [mul_div_cancel₀ _ hn.ne']
    unfold w root
    ring
  rw [hh]
  change _ = (1+2/(exp (demand (uniform P) k/n)-1))/n
  rw [e,exp_log (by positivity),show (1/n+w)/w-1 = 1/(n*w) by field_simp;ring]
  field_simp

theorem comparison :
    baseline (Fintype.card ι) (affinity B) ≤ noise P B ∧
    (baseline (Fintype.card ι) (affinity B) = noise P B →
      ∀ i, P.p i = 1/(Fintype.card ι:ℝ)) := by
  obtain ⟨k,hk,h⟩ := crossing (uniform P) B
  rw [← h,← uniform_exact P hk]
  have hn := (mix_value (flatten P) hk).1
  constructor
  · linarith only [hn,profile_gap P (uniform P) hk B h.ge,defect_nn P B k]
  intro he i
  by_contra hh
  exact (strict_mixing (flatten P) hk ⟨i,i,by positivity,hh⟩ B h.ge).ne he

end RingFlow
