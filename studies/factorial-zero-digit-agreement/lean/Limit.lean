import Witness
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
namespace Trail
noncomputable section
open Nat Filter
open scoped Topology

def θ (b : ℕ) : ℝ := 1/(L b:ℝ)
def err (b n : ℕ) : ℕ := b*(Nat.log 2 n + 2)

variable {b p n : ℕ}

theorem digits_bound (h : p ∈ b.primeFactors) (n : ℕ) :
    σ p n ≤ b*(Nat.log 2 n+1) := by
  obtain ⟨hp,d,hb⟩ := mem_primeFactors.mp h
  have h₁ : (p.digits n).length ≤ Nat.log 2 n+1 :=
    (digits_length_le_iff hp.one_lt _).mpr
      (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1<2) n)
        (Nat.pow_le_pow_left hp.two_le _))
  refine (mass _ (fun _ hd => digits_lt_base hp.one_lt hd)).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul (le_trans (Nat.sub_le _ _) (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) d)) h₁

theorem lower (hb : 1<b) (n : ℕ) : n ≤ L b * Z b n + err b n := by
  by_contra! h
  have t : Z b n+1 ≤ Z b n := by
    rw [criterion hb]
    intro p hp
    have a := Nat.mul_le_mul_right (Z b n+1) (bounded hp)
    have d := digits_bound hp n
    have e := Llt hb
    unfold err at h
    nlinarith
  omega

theorem asymptotic (hb : 1<b) (hn : 0<n) :
    θ b-(err b n:ℝ)/n ≤ (Z b n:ℝ)/n ∧ (Z b n:ℝ)/n ≤ θ b := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  have l : (1:ℝ)≤L b := by exact_mod_cast (positive hb)
  have u : (0:ℝ)<L b := by linarith
  have a : (n:ℝ) ≤ (L b:ℝ)*Z b n + err b n := by exact_mod_cast lower hb n
  have c : (L b:ℝ)*Z b n < (n:ℝ) := by exact_mod_cast ceiling hb hn
  unfold θ
  constructor
  · field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) (err b n)]
  · field_simp
    linarith

theorem logRatio : Tendsto (fun n : ℕ => (Nat.log 2 n:ℝ)/n) atTop (𝓝 0) := by
  have hl := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hg := (Real.tendsto_pow_log_div_mul_add_atTop (Real.log 2) 0 1 hl.ne').comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_const_nhds.squeeze' hg
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h : (0:ℝ)<n := by exact_mod_cast hn
    have t : (2:ℝ)^Nat.log 2 n ≤ (n:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
    have e := Real.log_le_log (by positivity) t
    rw [Real.log_pow] at e
    simp only [Function.comp_apply,pow_one,add_zero]
    field_simp
    exact e

theorem limit (hb : 1<b) : Tendsto (fun n : ℕ => (Z b n:ℝ)/n) atTop (𝓝 (θ b)) := by
  have a : Tendsto (fun n : ℕ => (err b n:ℝ)/n) atTop (𝓝 0) := by
    have u := (logRatio.add ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ)))).const_mul (b:ℝ)
    simpa only [err,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,add_div,mul_div_assoc,add_zero,mul_zero]
      using u
  have g := (tendsto_const_nhds (x:=θ b)).sub a
  rw [sub_zero] at g
  apply g.squeeze' tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using (asymptotic hb hn).1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using (asymptotic hb hn).2

end
end Trail
