import Anchor

/-! Existence and uniqueness of the tuning parameter for every positive finite law. -/

noncomputable section
namespace Ancillary

open Finset Set

variable {I : Type} [Fintype I] {N : I → ℕ} {p : I → ℝ}

def tiltGap (N : I → ℕ) (p : I → ℝ) (a : ℝ) : ℝ :=
  mix p (fun i => edge (N i) a - centre (N i) a)

theorem gap_eq (N : I → ℕ) (p : I → ℝ) (a : ℝ) :
    tiltGap N p a = mix p (fun i => edge (N i) a) - mix p (fun i => centre (N i) a) := by
  simp only [tiltGap,mix,mul_sub,sum_sub_distrib]

theorem local_gap {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    edge n a - centre n a < edge n b - centre n b := by
  have p : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have q : 0 < (n : ℝ)+a := by linarith
  have r : 0 < (n : ℝ)+b := by linarith
  have c : centre n b < centre n a := div_lt_div_of_pos_left p (by positivity) (by nlinarith)
  have z : a / (n + a) < b / (n + b) := by
    rw [div_lt_div_iff₀ q r]
    nlinarith
  have e : edge n a < edge n b := by
    rw [edge,edge,← div_pow,← div_pow]
    nlinarith [div_nonneg ha q.le]
  linarith

theorem gap_mono [Nonempty I] (hn : ∀ i, 0 < N i) (hp : ∀ i, 0 < p i)
    {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : tiltGap N p a < tiltGap N p b :=
  sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
    mul_lt_mul_of_pos_left (local_gap (hn i) ha h) (hp i)

theorem calibration_unique [Nonempty I] (hn : ∀ i, 0 < N i) (hp : ∀ i, 0 < p i)
    {a b X Y : ℝ} (ha : 0 < a) (hb : 0 < b) (u : Balance N p a X) (v : Balance N p b Y) :
    a = b := by
  have e : tiltGap N p a = tiltGap N p b := by rw [gap_eq,gap_eq,u.1,u.2,v.1,v.2]; ring
  rcases lt_trichotomy a b with h|h|h
  · exact ((gap_mono hn hp ha.le h).ne e).elim
  · exact h
  · exact ((gap_mono hn hp hb.le h).ne e.symm).elim

theorem calibration (hn : ∀ i, 0 < N i) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ a R, 0 < a ∧ Balance N p a R := by
  let b : ℝ := (∑ i, (N i : ℝ)) + 1
  have f (i : I) : 0 < (N i : ℝ) := Nat.cast_pos.mpr (hn i)
  have g : 0 ≤ ∑ i, (N i : ℝ) := sum_nonneg fun i _ => (f i).le
  have hb : 0 < b := by unfold b; linarith
  obtain ⟨j,y⟩ : ∃ j, 0 < p j := by
    by_contra! t
    have z := sum_nonpos (s := Finset.univ) (fun j _ => t j)
    linarith
  have d (i : I) : edge (N i) 0 - centre (N i) 0 < 0 := by
    have t := f i
    exact sub_neg.mpr (div_lt_div_of_pos_right (show (0 : ℝ)^2 < N i by nlinarith) (by positivity))
  have e (i : I) : 0 < edge (N i) b - centre (N i) b := by
    have u := single_le_sum (f := fun j => (N j : ℝ)) (fun j _ => (f j).le) (mem_univ i)
    have z : (N i : ℝ) < b^2 := by unfold b; nlinarith
    exact sub_pos.mpr (div_lt_div_of_pos_right z (by positivity))
  have h0 : tiltGap N p 0 < 0 := sum_neg' (fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hp i) (d i).le) ⟨j,mem_univ _,mul_neg_of_pos_of_neg y (d j)⟩
  have h1 : 0 < tiltGap N p b := sum_pos' (fun i _ =>
    mul_nonneg (hp i) (e i).le) ⟨j,mem_univ _,mul_pos y (e j)⟩
  have cont : ContinuousOn (tiltGap N p) (Icc 0 b) := by
    unfold tiltGap mix
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_const.mul
    have h : ∀ x ∈ Icc 0 b, ((N i : ℝ)+x)^2 ≠ 0 :=
      fun _ t => pow_ne_zero _ (add_pos_of_pos_of_nonneg (f i) t.1).ne'
    have d : ContinuousOn (fun x => ((N i : ℝ)+x)^2) (Icc 0 b) :=
      (continuousOn_const.add continuousOn_id).pow _
    exact ((continuousOn_id.pow 2).div d h).sub (continuousOn_const.div d h)
  obtain ⟨a,ha,w⟩ := intermediate_value_Icc hb.le cont (show (0 : ℝ) ∈
    Icc (tiltGap N p 0) (tiltGap N p b) from ⟨h0.le,h1.le⟩)
  refine ⟨a,_,lt_of_le_of_ne ha.1 (by rintro rfl; linarith),rfl,?_⟩
  rw [gap_eq] at w
  exact sub_eq_zero.mp w

end Ancillary
