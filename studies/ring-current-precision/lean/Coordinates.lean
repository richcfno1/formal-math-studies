import Flow

/-! Local expressions for the force and noise after a change of variables. -/
open Finset Real
noncomputable section
namespace RingFlow
variable {ι : Type} [Fintype ι] [Nonempty ι]

def force (x v : ℝ) := log ((x+v)/v)
def cost (x v : ℝ) := x*(x+2*v)
def affinity (B : Rates ι) := ∑ i, force 1 (B.b i)
def budget (P : Profile ι) (v : ι → ℝ) := ∑ i, force (P.p i) (v i)
def score (P : Profile ι) (v : ι → ℝ) := ∑ i, cost (P.p i) (v i)
def noise (P : Profile ι) (B : Rates ι) :=
  ∑ i, (1+2*B.b i)*(step P (potential P B) i)^2

variable (P : Profile ι) (B : Rates ι)

theorem force_pos {x v : ℝ} (hx : 0 < x) (hv : 0 < v) : 0 < force x v :=
  log_pos ((one_lt_div hv).mpr (by linarith))

theorem affinity_pos : 0 < affinity B :=
  sum_pos (fun i _ => force_pos one_pos (B.pos i)) univ_nonempty

theorem forward (i : ι) : (1+B.b i)*step P (potential P B) i = P.p i + potential P B i := by
  rw [add_mul,one_mul,corrected P B]
  unfold step
  ring

theorem affinity_eq : affinity B = budget P (potential P B) := by
  let v := potential P B
  have hv : Legal P v := legal P B
  have he (i) : force 1 (B.b i) = log (P.p i+v i)-log (v (P.s i)) := by
    rw [← log_div (add_pos (P.pos _) (hv.1 _)).ne' (hv.1 _).ne']
    unfold force v
    rw [← forward P B i,← corrected P B i, mul_div_mul_right _ _ (hv.2 i).ne']
  have hf (i) : force (P.p i) (v i) = log (P.p i+v i)-log (v i) :=
    log_div (add_pos (P.pos _) (hv.1 _)).ne' (hv.1 _).ne'
  change ∑ i, force 1 (B.b i) = ∑ i, force (P.p i) (v i)
  simp_rw [he,hf]
  rw [sum_sub_distrib,sum_sub_distrib,Equiv.sum_comp P.s (fun i => log (v i))]

theorem noise_eq : noise P B = score P (potential P B) := by
  let v := potential P B
  have he (i) : (1+2*B.b i)*step P v i^2 =
      (P.p i+v i)^2 - v (P.s i)^2 := by
    unfold v
    rw [← forward P B i,← corrected P B i]
    ring
  have hf (i) : cost (P.p i) (v i) = (P.p i+v i)^2 - v i^2 := by unfold cost;ring
  change ∑ i, (1+2*B.b i)*step P v i^2 = ∑ i, cost (P.p i) (v i)
  simp_rw [he,hf]
  rw [sum_sub_distrib,sum_sub_distrib,Equiv.sum_comp P.s (fun i => v i^2)]

theorem noise_pos : 0 < noise P B := by
  rw [noise_eq]
  apply sum_pos _ univ_nonempty
  intro i _
  have := P.pos i
  have := (legal P B).1 i
  unfold cost
  positivity

theorem flat_exists {A : ℝ} (ha : 0 < A) : ∃ B : Rates ι, affinity B = A := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by unfold n;positivity
  have he : 0 < exp (A/n)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (div_pos ha hn))
  let B : Rates ι := ⟨fun _ => 1/(exp (A/n)-1),fun _ => by positivity⟩
  have h (i) : force 1 (B.b i) = A/n := by
    unfold force
    rw [show (1+B.b i)/B.b i = exp (A/n) by dsimp [B];field_simp;ring,log_exp]
  refine ⟨B,?_⟩
  simp only [affinity,h,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel₀ _ hn.ne'
end RingFlow
