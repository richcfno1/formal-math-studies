import Arcs

noncomputable section
namespace Fusion
variable {ι : Type*}

variable (G : Graph ι) (M : Mass ι) (y : ι → ℝ) (q r : Flow ι)

def toward (a : ℝ) : Flow ι := fun i j => q i j + a * (r i j - q i j)

namespace Graph

theorem toward_box (hq : G.box q) (hr : G.box r) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    G.box (toward q r a) := by
  constructor
  · intro i j
    change 0 ≤ q i j + a * (r i j - q i j)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ q i j from hq.1 i j),
      mul_nonneg ha (show 0 ≤ r i j from hr.1 i j)]
  intro i j
  unfold toward
  nlinarith only [mul_le_mul_of_nonneg_left (hq.2 i j) (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left (hr.2 i j) ha]

end Graph

variable [Fintype ι]

def back (i : ι) := y i - divg q i / M.m i
def dual := ∑ i, (y i * divg q i - (divg q i)^2 / (2 * M.m i))
def bend := ∑ i, (divg r i - divg q i)^2 / (2 * M.m i)

theorem divg_toward (a : ℝ) (i : ι) :
    divg (toward q r a) i = divg q i + a * (divg r i - divg q i) := by
  simp only [divg,toward,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem expansion (a : ℝ) :
    dual M y (toward q r a) - dual M y q =
    a * (pair (back M y q) (divg r) - pair (back M y q) (divg q)) - a^2 * bend M q r := by
  simp only [dual,pair,back,bend,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [divg_toward]
  have hm := M.pos i
  field_simp
  ring

theorem slope_sign {b c : ℝ} (h : ∀ a : ℝ, 0 < a → a ≤ 1 → a*b-a^2*c ≤ 0) : b ≤ 0 := by
  by_contra! hb
  have hc : b ≤ c := by linarith only [h 1 one_pos le_rfl]
  have hd := hb.trans_le hc
  let a := b / (2*c)
  have ha : 0 < a := by unfold a; positivity
  have hu : a ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*c)).mpr (by linarith)
  have he : a*(2*c) = b := div_mul_cancel₀ b (by positivity)
  nlinarith only [h a ha hu,congrArg (fun z => a*z) he,mul_pos ha hb]

theorem dual_tight (hq : G.box q) (h : ∀ v, G.box v → dual M y v ≤ dual M y q) :
    G.tight q (back M y q) := by
  let x := back M y q
  let z := G.greedy x
  have hz : G.tight z x := G.greedy_tight x
  have he := (G.slack_zero x z hz.1).mpr hz
  have hs : pair x (divg z) - pair x (divg q) ≤ 0 := by
    apply slope_sign (c := bend M q z)
    intro a ha hb
    rw [← expansion]
    exact sub_nonpos.mpr (h _ (G.toward_box q z hq hz.1 ha.le hb))
  apply (G.slack_zero x q hq).mp
  have hp := G.slack_pos x q hq
  unfold Graph.slack at he hp ⊢
  linarith only [hp,he,hs]

end Fusion
