import Walk

/-! Both endpoint laws, centered drift and the exact stationary second moment. -/
open Finset Real
noncomputable section
namespace RingFlow
variable {ι : Type} [Fintype ι] [Nonempty ι]

variable {P : Profile ι} {B : Rates ι} (C : Clock P B)
omit [Nonempty ι] in
theorem decompose (a b g : ι → ℝ) :
    ∑ j, P.p j * (plus P B C.t j * a j + minus P B C.t j * b j + stay P B C.t j * g j) =
      (∑ i, C.t*(1+B.b i)*(a i-g i)) +
      (∑ i, C.t*B.b i*(b (P.s i)-g (P.s i))) + ∑ i, P.p i*g i := by
  have h (j) : P.p j * (plus P B C.t j * a j + minus P B C.t j * b j +
      stay P B C.t j * g j) =
      C.t*(1+B.b j)*(a j-g j) + C.t*B.b (P.s.symm j)*(b j-g j) + P.p j*g j := by
    have hp := P.pos j
    unfold stay plus minus
    field_simp
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib]
  congr 2
  exact Fintype.sum_equiv P.s.symm _ _ fun i => by simp

omit [Nonempty ι] in
theorem final_law (d : ι → ℝ) (n : ℕ) (g : ι → ℝ) :
    paths C d n (fun _ i _ => g i) = ∑ i, P.p i*g i := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [paths]
    unfold advance
    rw [ih]
    rw [decompose C (fun i => g (P.s i)) (fun i => g (P.s.symm i)) g,← sum_add_distrib]
    simp only [Equiv.symm_apply_apply]
    have he (i) : C.t*(1+B.b i)*(g (P.s i)-g i)+C.t*B.b i*(g i-g (P.s i)) =
        C.t*g (P.s i)-C.t*g i := by ring
    simp_rw [he]
    rw [sum_sub_distrib,← mul_sum,← mul_sum,Equiv.sum_comp,sub_self,zero_add]

def inc (P : Profile ι) (B : Rates ι) := step P (potential P B)

theorem drift (j : ι) :
    plus P B C.t j * inc P B j - minus P B C.t j * inc P B (P.s.symm j) = C.t := by
  have he := corrected P B (P.s.symm j)
  rw [Equiv.apply_symm_apply] at he
  have hp := P.pos j
  unfold plus minus inc
  field_simp
  linear_combination C.t * forward P B j - C.t * he

def localVar (C : Clock P B) (j : ι) :=
  plus P B C.t j * (inc P B j)^2 +
  minus P B C.t j * (inc P B (P.s.symm j))^2 - C.t^2

theorem local_total :
    ∑ j, P.p j * localVar C j = C.t * noise P B - C.t^2 := by
  unfold localVar
  simp only [mul_sub,sum_sub_distrib,← sum_mul,P.mass,one_mul]
  congr 1
  have h := decompose C (fun j => inc P B j ^ 2)
    (fun j => inc P B (P.s.symm j) ^ 2) (fun _ => 0)
  simp only [mul_zero,add_zero,sub_zero,Equiv.symm_apply_apply,sum_const_zero] at h
  rw [h,← sum_add_distrib,noise,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold inc
  ring

theorem centered (n : ℕ) : paths C (inc P B) n (fun _ _ x => x) = 0 := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths,← ih]
    congr 1
    funext i j x
    unfold advance stay
    linear_combination drift C j

theorem second (n : ℕ) :
    paths C (inc P B) n (fun _ _ x => x^2) = n*(C.t*noise P B-C.t^2) := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    have he : advance C (inc P B) (fun _ _ x => x^2) =
        fun _ j x => x^2 + localVar C j := by
      funext i j x
      unfold advance stay localVar
      linear_combination (2*x-2*C.t) * drift C j
    rw [paths,he,path_add,ih,final_law,local_total,Nat.cast_succ]
    ring
end RingFlow
