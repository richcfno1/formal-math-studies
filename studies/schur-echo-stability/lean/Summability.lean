import Growth
import Mathlib.Analysis.SpecialFunctions.Exp

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}
open Filter Topology
variable {f g l : ℝ → ℕ → ℝ}

theorem uniform_cap (hr : ∀ j, R j < 1) (hs : Summable R) :
    ∃ q < (1 : ℝ), ∀ j, R j ≤ q := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  obtain ⟨i,_,hi⟩ := exists_max_image (range (k+1)) R ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨max (R i) (1/2),max_lt (hr i) (by norm_num),fun j => ?_⟩
  by_cases h : k ≤ j
  · exact (hk j h).le.trans (le_max_right _ _)
  · exact (hi j (mem_range.mpr (by omega))).trans (le_max_left _ _)

theorem odds_low {x : ℝ} (hx : 0 < x) (hu : x < 1) : x + 1 ≤ odds x := by
  rw [odds,le_div_iff₀ (by linarith : 0 < 1-x)]
  nlinarith

theorem product_lower (hr : ∀ j, 0 < R j ∧ R j < 1) :
    ∀ k, (∑ j ∈ range k, R j) + 1 ≤ ∏ j ∈ range k, odds (R j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : 0 ≤ ∑ j ∈ range k, R j := sum_nonneg fun _ _ => (hr _).1.le
      have hk := (hr k).1
      rw [sum_range_succ,prod_range_succ]
      apply le_trans _ (mul_le_mul ih (odds_low hk (hr k).2) (by linarith) (by linarith))
      nlinarith

theorem sum_lower (hr : ∀ j, 0 < R j ∧ R j < 1) (n : ℕ) :
    (∑ j ∈ range n, R j) + 1 ≤ gain R n := by
  have ht := product_lower hr
  have hs : 0 ≤ ∑ j ∈ range n, R j := sum_nonneg fun _ _ => (hr _).1.le
  rw [gain_product (fun j _ => hr j)]
  exact (ht n).trans (le_mul_of_one_le_left (by linarith [ht n]) (by linarith [(hr n).1]))

theorem bounded_iff_sum (hr : ∀ j, 0 < R j ∧ R j < 1) :
    (∃ C, ∀ n, cost R flat n ≤ C) ↔ Summable R := by
  constructor
  · rintro ⟨C,hC⟩
    let c := R 0 / (1+R 0)
    have hc : 0 < c := div_pos (hr 0).1 (by linarith [(hr 0).1])
    rw [summable_iff_not_tendsto_nat_atTop_of_nonneg (fun j => (hr j).1.le)]
    intro h
    obtain ⟨n,hn⟩ := (h.eventually (eventually_ge_atTop (C/c))).exists
    have hx : C ≤ (∑ j ∈ range n, R j) * c := (div_le_iff₀ hc).mp hn
    have he : c * gain R n ≤ C := (envelope (n := n) (fun j _ => hr j)).1.trans (hC n)
    linarith only [hx,he,mul_le_mul_of_nonneg_left (sum_lower hr n) hc.le,hc]
  · intro h
    obtain ⟨u,hu,hb⟩ := uniform_cap (fun i => (hr i).2) h
    let c := 2/(1-u)
    have hc : 0 < c := div_pos (by norm_num) (by linarith)
    refine ⟨2*Real.exp (c * ∑' i, R i),fun n => ?_⟩
    have he : ∀ j, R j + 1 ≤ odds (R j) ∧ odds (R j) ≤ Real.exp (c * R j) := by
      intro j
      obtain ⟨hp,hq⟩ := hr j
      refine ⟨odds_low hp hq,le_trans ?_ (Real.add_one_le_exp _)⟩
      rw [odds,div_le_iff₀ (by linarith : 0 < 1-R j)]
      have hid : c * (1-u) = 2 := div_mul_cancel₀ _ (by linarith)
      have hb' : 2 ≤ c * (1-R j) := hid.ge.trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (hb j) 1) hc.le)
      linarith only [mul_le_mul_of_nonneg_right hb' hp.le]
    have hcap : Caps R (n+1) := fun j _ => hr j
    apply (envelope hcap).2.trans
    rw [gain_product hcap]
    have hg : ∀ k, (∏ j ∈ range k, odds (R j)) ≤ Real.exp (c * ∑ j ∈ range k, R j) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ,prod_range_succ,mul_add,Real.exp_add]
        exact mul_le_mul ih (he k).2 (by linarith [(he k).1,(hr k).1]) (Real.exp_pos _).le
    have hs : 0 ≤ ∑ j ∈ range n, R j := sum_nonneg fun _ _ => (hr _).1.le
    exact mul_le_mul (by linarith [(hr n).2])
      ((hg n).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (h.sum_le_tsum (range n) (fun i _ => (hr i).1.le)) hc.le))) (by linarith [product_lower hr n])
        (by norm_num)

end Echo
