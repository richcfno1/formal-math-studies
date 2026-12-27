import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The inverse current corrector on a finite permutation. -/
open Finset
noncomputable section
namespace RingFlow

variable {ι : Type} [Fintype ι] [Nonempty ι]

structure Profile (ι : Type) [Fintype ι] where
  s : Equiv.Perm ι
  p : ι → ℝ
  pos : ∀ i, 0 < p i
  mass : ∑ i, p i = 1

structure Rates (ι : Type) where
  b : ι → ℝ
  pos : ∀ i, 0 < b i

def step (P : Profile ι) (v : ι → ℝ) (i : ι) := P.p i + v i - v (P.s i)

def Legal (P : Profile ι) (v : ι → ℝ) := (∀ i, 0 < v i) ∧ ∀ i, 0 < step P v i

def balance (P : Profile ι) (B : Rates ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v i := (1+B.b i)*v (P.s i) - B.b i*v i
  map_add' v w := by ext; simp; ring
  map_smul' c v := by ext; simp; ring

def Correct (P : Profile ι) (B : Rates ι) (v : ι → ℝ) :=
  ∀ i, B.b i * step P v i = v (P.s i)

variable (P : Profile ι) (B : Rates ι) {v w : ι → ℝ}

theorem injective : Function.Injective (balance P B) := by
  intro v w he
  obtain ⟨j,_,hm⟩ := exists_max_image univ (fun i => |v i-w i|) univ_nonempty
  let i := P.s.symm j
  have hij : P.s i = j := P.s.apply_symm_apply _
  have h : (1+B.b i)*(v j-w j) = B.b i*(v i-w i) := by
    have ht := congrFun he i
    change (1+B.b i)*v (P.s i)-B.b i*v i = (1+B.b i)*w (P.s i)-B.b i*w i at ht
    rw [hij] at ht
    linarith only [ht]
  have hb := B.pos i
  have ht := congrArg abs h
  rw [abs_mul,abs_mul,abs_of_pos (by linarith : 0 < 1+B.b i),abs_of_pos hb] at ht
  have hle := mul_le_mul_of_nonneg_left (hm i (mem_univ _)) hb.le
  funext k
  apply sub_eq_zero.mp
  exact abs_nonpos_iff.mp (by linarith only [ht,hle,hm k (mem_univ _)])

omit [Nonempty ι] in
theorem correct_iff : Correct P B v ↔ balance P B v = (fun i => B.b i * P.p i) := by
  unfold Correct step
  rw [funext_iff]
  apply forall_congr'
  intro i
  change _ ↔ (1+B.b i)*v (P.s i)-B.b i*v i = B.b i*P.p i
  constructor <;> intro h <;> linarith

theorem correct_exists : ∃! v, Correct P B v := by
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective (injective P B) (fun i => B.b i*P.p i)
  exact ⟨v,(correct_iff P B).mpr hv,fun _ hw =>
    injective P B (((correct_iff P B).mp hw).trans hv.symm)⟩

def potential := Classical.choose (correct_exists P B)

theorem corrected : Correct P B (potential P B) := (Classical.choose_spec (correct_exists P B)).1

theorem legal : Legal P (potential P B) := by
  let v := potential P B
  have h : ∀ i, B.b i * step P v i = v (P.s i) := corrected P B
  obtain ⟨j,_,hm⟩ := exists_min_image univ v univ_nonempty
  have hp : ∀ i, 0 < v i := by
    let i := P.s.symm j
    have hij : P.s i = j := P.s.apply_symm_apply _
    have hd : 0 < step P v i := by
      unfold step
      rw [hij]
      linarith [P.pos i,hm i (mem_univ _)]
    have hj := (mul_pos (B.pos i) hd).trans_eq (h i)
    rw [hij] at hj
    exact fun k => hj.trans_le (hm k (mem_univ _))
  exact ⟨hp,fun i => pos_of_mul_pos_right ((hp _).trans_eq (h i).symm) (B.pos i).le⟩

def recover (hv : Legal P v) : Rates ι where
  b i := v (P.s i) / step P v i
  pos i := div_pos (hv.1 (P.s i)) (hv.2 i)

theorem recover_potential (hv : Legal P v) : potential P (recover P hv) = v := by
  apply (correct_exists P _).unique (corrected P _)
  exact fun i => div_mul_cancel₀ _ (hv.2 i).ne'

theorem potential_inj : Function.Injective (potential P) := by
  intro B C he
  have h : B.b = C.b := by
    funext i
    apply mul_right_cancel₀ (legal P C |>.2 i).ne'
    rw [corrected P C,← he,corrected P B]
  cases B
  cases C
  congr

omit [Nonempty ι] in
theorem unit_sum (v : ι → ℝ) : ∑ i, step P v i = 1 := by
  simp only [step,sum_sub_distrib,sum_add_distrib,P.mass,Equiv.sum_comp,add_sub_cancel_right]

end RingFlow
