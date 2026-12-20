import Cost
import Outputs
import Split

/-! # Pairwise intersection count for rooted forests -/

namespace ForestMeet
open Finset
noncomputable section

variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem split_score (A B C D : Model ι) (i : ι)
    (hp : ∀ j, (A.scale : ℝ) * A.p j = ((A.scale : ℝ) - 1) * C.p j + D.p j)
    (hw : ∀ j, (A.scale : ℝ) * A.w j =
      ((A.scale : ℝ) - 1) * C.w j + D.w j + toll A.scale * chi i j) :
    A.scale * score A B = ((A.scale : ℝ)-1)*score C B + score D B + toll A.scale*B.p i := by
  have hh : toll A.scale*B.p i = ∑ j, toll A.scale * chi i j * B.p j := by
    simp [chi]
  rw [hh]
  unfold score
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc _ (A.w j), hp, hw]
  ring

theorem fixed_score {A B : Model ι} (ha : Valid A) (hb : Valid B)
    (ha' : A.n = 1) (hb' : B.n = 1) :
    score A B ≤ Real.log (outputs A B).card := by
  have z (X : Model ι) (h : Valid X) (h1 : X.n = 1) (i : ι) : X.w i = 0 := by
    have hz := sum_w h
    rw [h1, Nat.cast_one, Real.log_one] at hz
    exact (sum_eq_zero_iff_of_nonneg (fun i _ => w_nonneg h i)).mp hz i (mem_univ i)
  have ho : 1 ≤ ((outputs A B).card : ℝ) := by
    exact_mod_cast (Nat.cast_pos.mp (out_pos ha hb) : 1 ≤ (outputs A B).card)
  simpa only [score, z A ha ha', z B hb hb', mul_zero, zero_mul, add_zero, sum_const_zero]
    using Real.log_nonneg ho

theorem split_bound {A B : Model ι} (ha : Valid A) (hb : Valid B)
    (hM : 2 ≤ A.scale) (hord : B.scale ≤ A.scale)
    (ih : ∀ C D : Model ι, Valid C → Valid D → C.n + D.n < A.n + B.n →
      score C D ≤ Real.log (outputs C D).card) :
    score A B ≤ Real.log (outputs A B).card := by
  obtain ⟨i,C,D,hc,hd,hcn,hdn,hca,hda,h0,h1,hp,hw⟩ := splitting ha hM
  have hM' : (2 : ℝ) ≤ A.scale := by exact_mod_cast hM
  have hpos : 0 < (A.scale : ℝ) := by linarith
  have hw0 : 0 ≤ (A.scale : ℝ)-1 := by linarith
  have ic := ih C B hc hb (by omega)
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [split_score A B C D i hp hw]
  by_cases hi : i ∈ B.top
  · obtain ⟨E,he,_,hes,h2,hen,hcost⟩ := retain hb hd hi hord
    rw [score_swap B D, score_swap E D] at hcost
    have ie := ih D E hd he (by omega)
    have ho := out_add hca hda hes h0 h1 h2
    have hlog := Real.log_le_log (add_pos (out_pos hc hb) (out_pos hd he)) ho
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog hpos.le)
    refine le_trans ?_ (pack hM' (out_pos hc hb) (out_pos hd he))
    linarith only [hcost, ie, mul_le_mul_of_nonneg_left ic hw0]
  · rw [p_off hb hi, mul_zero, add_zero]
    have id' := ih D B hd hb (by omega)
    have h₀ := ic.trans (Real.log_le_log (out_pos hc hb)
      (out_mono hca (Subset.refl B.rows)))
    have h₁ := id'.trans (Real.log_le_log (out_pos hd hb)
      (out_mono hda (Subset.refl B.rows)))
    linarith only [mul_le_mul_of_nonneg_left h₀ hw0, h₁]

/-- The two inputs may use unrelated partitions and rooted trees. -/
theorem forest_bound {A B : Model ι} (ha : Valid A) (hb : Valid B) :
    score A B ≤ Real.log (outputs A B).card := by
  suffices aux : ∀ n, ∀ X Y : Model ι, Valid X → Valid Y → X.n + Y.n = n →
      score X Y ≤ Real.log (outputs X Y).card from aux _ _ _ ha hb rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X Y hx hy he
    rcases le_total Y.scale X.scale with h | h
    · by_cases hm : 2 ≤ X.scale
      · exact split_bound hx hy hm h fun C D hc hd hlt => ih _ (hlt.trans_eq he) C D hc hd rfl
      · exact fixed_score hx hy (scale_small hx (by omega)) (scale_small hy (by omega))
    · by_cases hm : 2 ≤ Y.scale
      · rw [score_swap, outputs_comm]
        exact split_bound hy hx hm h fun C D hc hd hlt => ih _ (by omega) C D hc hd rfl
      · exact fixed_score hx hy (scale_small hx (by omega)) (scale_small hy (by omega))

variable {κ : Type} [Fintype κ]

/-- The weighted contribution of one forest against a list of partners. -/
theorem average_side {A : Model ι} (ha : Valid A) (F : κ → Model ι)
    (u : κ → ℝ) (r : ℝ) (hr : ∀ j, r ≤ ∑ y, u y * (F y).p j) :
    r * Real.log A.rows.card ≤ ∑ y, u y * ∑ j, A.w j * (F y).p j := by
  rw [card_rows ha, ← sum_w ha, mul_sum]
  simp only [mul_sum]
  rw [sum_comm (f := fun y j => u y * (A.w j * (F y).p j))]
  refine sum_le_sum fun j _ => ?_
  refine (mul_le_mul_of_nonneg_right (hr j) (w_nonneg ha j)).trans_eq ?_
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

/-- A homogeneous form of the double-sampling inequality. Each label
can have its own forest. Probability weights are a special case. -/
theorem forest_mixture (F : κ → Model ι) (h : ∀ x, Valid (F x))
    (u : κ → ℝ) (hu : ∀ x, 0 ≤ u x) (r : ℝ)
    (hr : ∀ j, r ≤ ∑ x, u x * (F x).p j) :
    2*r*(∑ x, u x * Real.log (F x).rows.card) ≤
      ∑ x, ∑ y, u x * u y * Real.log (outputs (F x) (F y)).card := by
  let d (x y : κ) := u x * (u y * ∑ j, (F x).w j * (F y).p j)
  have hside : r*(∑ x, u x * Real.log (F x).rows.card) ≤ ∑ x, ∑ y, d x y := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (average_side (h x) F u r hr) (hu x)).trans_eq
      (mul_sum _ _ _)
  have hswap : (∑ x, ∑ y, d x y) = ∑ x, ∑ y, d y x := sum_comm
  calc
    _ ≤ (∑ x, ∑ y, d x y) + ∑ x, ∑ y, d y x := by linarith only [hside, hswap]
    _ = ∑ x, ∑ y, u x * u y * score (F x) (F y) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      have he : ∑ j, (F x).p j * (F y).w j = ∑ j, (F y).w j * (F x).p j :=
        sum_congr rfl fun _ _ => mul_comm _ _
      unfold d score
      rw [sum_add_distrib, he]
      ring
    _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (forest_bound (h x) (h y)) (mul_nonneg (hu x) (hu y))

/-- Two different three-vertex trees with roots 2 and 1. -/
theorem forks_example :
    let pt := fun i : Fin 3 => rooted (fixed ∅) i
    let A := rooted (parallel (pt 0) (pt 1)) 2
    let B := rooted (parallel (pt 0) (pt 2)) 1
    Valid A ∧ Valid B ∧ A.rows.card = 5 ∧ B.rows.card = 5 ∧
      (outputs A B).card = 7 ∧ score A B ≤ Real.log 7 := by
  intro pt A B
  have ht (i : Fin 3) : Valid (pt i) := Valid.root (Valid.leaf _) (notMem_empty i)
  have ha : Valid A := Valid.root (Valid.prod (ht 0) (ht 1) (by decide)) (by decide)
  have hb : Valid B := Valid.root (Valid.prod (ht 0) (ht 2) (by decide)) (by decide)
  have ho : (outputs A B).card = 7 := by decide
  refine ⟨ha, hb, ?_, ?_, ho, ?_⟩
  · rw [card_rows ha]; rfl
  · rw [card_rows hb]; rfl
  · simpa only [ho, Nat.cast_ofNat] using forest_bound ha hb

end
end ForestMeet
