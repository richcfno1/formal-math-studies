import Laws

/-! Two-node rule with the prescribed third moment. -/
open Set
noncomputable section
namespace Moment
variable {W : Window} {z : ℝ}

def p (W : Window) (z : ℝ) := (z - Real.sqrt (z^2+4*W.v))/2

def q (W : Window) (z : ℝ) := (z + Real.sqrt (z^2+4*W.v))/2

theorem pq_add (W : Window) (z : ℝ) : p W z + q W z = z := by unfold p q;ring

theorem pq_mul (W : Window) (z : ℝ) : p W z * q W z = -W.v := by
  unfold p q
  linear_combination -Real.sq_sqrt (show 0 ≤ z^2+4*W.v by linarith [sq_nonneg z,W.pv])/4

theorem pq_sign (W : Window) (z : ℝ) : p W z < 0 ∧ 0 < q W z := by
  have h := W.pv
  have hq := Real.sqrt_nonneg (z^2+4*W.v)
  have he := Real.sq_sqrt (show 0 ≤ z^2+4*W.v by linarith [sq_nonneg z])
  unfold p q
  constructor <;> nlinarith

theorem pq_order (W : Window) (z : ℝ) : p W z < q W z :=
  (pq_sign W z).1.trans (pq_sign W z).2

theorem product_rule (W : Window) (z x : ℝ) :
    (x-p W z)*(x-q W z) = x^2-z*x-W.v := by
  linear_combination pq_mul W z - x * pq_add W z

theorem band_pairs (W : Window) (z : ℝ) :
    z ∈ band W ↔ -W.a ≤ p W z ∧ q W z ≤ W.b := by
  obtain ⟨hp,hq⟩ := pq_sign W z
  have ha : 0 < q W z + W.a := add_pos hq W.pa
  have hb : 0 < W.b - p W z := by linarith [W.pb]
  have h1 := product_rule W z (-W.a)
  have h2 := product_rule W z W.b
  have l : left W ≤ z ↔ -W.a ≤ p W z := by
    unfold left
    rw [sub_le_iff_le_add,div_le_iff₀ W.pa]
    conv_rhs => rw [← mul_le_mul_iff_left₀ ha]
    constructor <;> intro h <;> linarith
  have r : z ≤ right W ↔ q W z ≤ W.b := by
    unfold right
    rw [le_sub_comm,div_le_iff₀ W.pb]
    conv_rhs => rw [← mul_le_mul_iff_left₀ hb]
    constructor <;> intro h <;> linarith
  exact and_congr l r

def binary (i j u v : ℝ) : Law :=
  ⟨Bool,inferInstance,fun k => if k then i else j,fun k => if k then u else v⟩

def gauss (W : Window) (z : ℝ) :=
  binary (q W z / (q W z-p W z)) (-p W z / (q W z-p W z)) (p W z) (q W z)

theorem mean_pair (i j u v : ℝ) (f : ℝ → ℝ) :
    avg (binary i j u v) f = i*f u + j*f v := by
  unfold avg
  change (∑ k : Bool, (if k then i else j) * f (if k then u else v)) = _
  rw [Fintype.sum_bool]
  simp

theorem gauss_value (W : Window) (z : ℝ) (f : ℝ → ℝ) :
    avg (gauss W z) f = (q W z*f (p W z) - p W z*f (q W z))/(q W z-p W z) := by
  rw [gauss,mean_pair,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
  ring

theorem gauss_slice (hz : z ∈ band W) : Slice W z (gauss W z) := by
  obtain ⟨hp,hq⟩ := pq_sign W z
  obtain ⟨ha,hb⟩ := (band_pairs W z).mp hz
  have hd := sub_pos.mpr (pq_order W z)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro k
    change Bool at k
    cases k
    · exact (div_pos (neg_pos.mpr hp) hd).le
    · exact (div_pos hq hd).le
  · intro k
    change Bool at k
    cases k
    · exact ⟨ha.trans (pq_order W z).le,hb⟩
    · exact ⟨ha,(pq_order W z).le.trans hb⟩
  · have h := gauss_value W z (fun _ => 1)
    simpa [avg,sub_ne_zero.mpr (pq_order W z).ne'] using h
  · rw [gauss_value]
    ring
  · rw [gauss_value,div_eq_iff hd.ne']
    linear_combination (p W z-q W z) * pq_mul W z
  · rw [gauss_value,div_eq_iff hd.ne']
    linear_combination (p W z^2-q W z^2) * pq_mul W z -
      W.v*(p W z-q W z)*pq_add W z

theorem gauss_cont (W : Window) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-W.a) W.b)) :
    ContinuousOn (fun z => avg (gauss W z) f) (band W) := by
  have hp : Continuous (p W) := by unfold p;fun_prop
  have hq : Continuous (q W) := by unfold q;fun_prop
  have hL := hf.comp hp.continuousOn (s := band W) (fun z hz =>
    ⟨((band_pairs W z).mp hz).1,(pq_order W z).le.trans ((band_pairs W z).mp hz).2⟩)
  have hR := hf.comp hq.continuousOn (s := band W) (fun z hz =>
    ⟨((band_pairs W z).mp hz).1.trans (pq_order W z).le,((band_pairs W z).mp hz).2⟩)
  simp_rw [gauss_value]
  exact ((hq.continuousOn.mul hL).sub (hp.continuousOn.mul hR)).div
    (hq.sub hp).continuousOn (fun z _ => (sub_pos.mpr (pq_order W z)).ne')
end Moment
