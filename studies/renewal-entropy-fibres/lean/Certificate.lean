import Dual
import Remainders

/-!
# A seven-digit separation certificate

Four tests suffice. The two positive upper bounds force the first
decreases. Negative lower bounds handle the remaining alternatives.
-/

noncomputable section
namespace Renewal

variable {q : ℝ} {a b : Mask}

set_option maxHeartbeats 800000 in
theorem cuts (h : Plastic q) (hd : Close q a b) :
    cut q a b 6 12 ≤ 866/100 ∧ cut q a b 7 12 ≤ 67/10 ∧
    -(2024/100) ≤ cut q a b 11 23 ∧ -(1374/100) ≤ cut q a b 10 21 := by
  have cert (u v : ℝ) (n : ℕ) (hu : u ≤ v)
      (he : 6 + (n:ℝ) = v) (hs : |2*(-1)-u-v| ≤ 50) (k : ℝ)
      (hb : 1/1000 + (151/200)^6 * cost u v 6 n ≤ k) :
      -k ≤ cut q a b u v ∧ cut q a b u v ≤ k :=
    abs_le.mp ((cut_bound h hd hu he hs).trans hb)
  refine ⟨(cert 6 12 6 (by norm_num) (by norm_num) (by norm_num) _ ?_).2,
    (cert 7 12 6 (by norm_num) (by norm_num) (by norm_num) _ ?_).2,
    (cert 11 23 17 (by norm_num) (by norm_num) (by norm_num) _ ?_).1,
    (cert 10 21 15 (by norm_num) (by norm_num) (by norm_num) _ ?_).1⟩
  all_goals norm_num [cost, quad]

def Band (u x : ℝ) : Prop :=
  -u ≤ x ∧ x ≤ u ∧ (x < 0 → x ≤ -u+1/10000) ∧ (0 < x → u-1/10000 ≤ x)

theorem band_of (h : Plastic q) (a b : Mask) (i : ℕ) (u : ℝ)
    (hl : u-1/10000 ≤ (7548776/10000000)^i)
    (hr : (7548777/10000000)^i ≤ u) : Band u (weight q a b i) := by
  have h1 := hl.trans (pow_le_pow_left₀ (by norm_num) (plastic_bracket h).1 i)
  have h2 := (pow_le_pow_left₀ h.1.le (plastic_bracket h).2 i).trans hr
  have h3 := pow_pos h.1 i
  unfold Band weight
  rcases digit_cases a i with ha | ha <;> rcases digit_cases b i with hb | hb <;>
    rw [ha, hb] <;> constructor <;> try linarith only [h1,h2,h3]
  all_goals constructor
  all_goals first | linarith only [h1,h2,h3] | constructor <;> intro he <;> linarith only [h1,h2,h3,he]

set_option maxHeartbeats 800000 in
theorem forced_signs {x y z u v w : ℝ}
    (hx : Band (7549/10000) x) (hy : Band (5699/10000) y) (hz : Band (4302/10000) z)
    (hu : Band (3248/10000) u) (hv : Band (2452/10000) v) (hw : Band (1851/10000) w)
    (ha : 72+55*x+40*y+27*z+16*u+7*v ≤ 866/100)
    (hb : 84+66*x+50*y+36*z+24*u+14*v+6*w ≤ 67/10)
    (hc : -(2024/100) ≤ 253+220*x+189*y+160*z+133*u+108*v+85*w)
    (hd : -(1374/100) ≤ 210+180*x+152*y+126*z+102*u+80*v+60*w) :
    x < 0 ∧ y < 0 ∧ z < 0 ∧ 0 < u ∧ 0 < v ∧ 0 < w := by
  have x0 : x < 0 := by linarith only [ha, hy.1, hz.1, hu.1, hv.1]
  have y0 : y < 0 := by linarith only [ha, hx.1, hz.1, hu.1, hv.1]
  have x1 := hx.2.2.1 x0
  have y1 := hy.2.2.1 y0
  have z0 : z < 0 := by
    by_contra! zn
    have ze : z = 0 := by
      rcases zn.eq_or_lt with e | e
      · exact e.symm
      linarith only [ha, hx.1, hy.1, hz.2.2.2 e, hu.1, hv.1]
    have ue : u = 0 := by
      rcases lt_trichotomy u 0 with e | e | e
      · linarith only [hc, x1, y1, ze, hu.2.2.1 e, hv.2.1, hw.2.1]
      · exact e
      linarith only [hb, hx.1, hy.1, ze, hu.2.2.2 e, hv.1, hw.1]
    have ve : v = 0 := by
      rcases lt_trichotomy v 0 with e | e | e
      · linarith only [hc, x1, y1, ze, ue, hv.2.2.1 e, hw.2.1]
      · exact e
      linarith only [hb, hx.1, hy.1, ze, ue, hv.2.2.2 e, hw.1]
    have wp : 0 < w := by linarith only [hc,x1,y1,ze,ue,ve]
    linarith only [hb, hx.1, hy.1, ze, ue, ve, hw.2.2.2 wp]
  have z1 := hz.2.2.1 z0
  refine ⟨x0, y0, z0, ?_, ?_, ?_⟩
  · linarith only [hd, x1, y1, z1, hv.2.1, hw.2.1]
  · linarith only [hd, x1, y1, z1, hu.2.1, hw.2.1]
  · linarith only [hd, x1, y1, z1, hu.2.1, hv.2.1]

def Plus (a b : Mask) (i : ℕ) : Prop := bit a i = 1 ∧ bit b i = 0

theorem weight_pos {i : ℕ} (h : Plastic q) (hw : 0 < weight q a b i) : Plus a b i := by
  have hh := pos_of_mul_pos_right hw (pow_nonneg h.1.le i)
  unfold Plus
  rcases digit_cases a i with e | e <;> rcases digit_cases b i with f | f
  all_goals first | exact ⟨e,f⟩ | linarith only [e,f,hh]

theorem weight_neg {i : ℕ} (h : Plastic q) (hw : weight q a b i < 0) : Plus b a i := by
  apply weight_pos h
  unfold weight at *
  rw [← neg_sub, mul_neg]
  exact neg_pos.mpr hw

theorem forced_prefix (h : Plastic q) (hd : Close q a b) (hp : Plus a b 0) :
    Plus b a 1 ∧ Plus b a 2 ∧ Plus b a 3 ∧ Plus a b 4 ∧ Plus a b 5 ∧ Plus a b 6 := by
  have h0 : weight q a b 0 = 1 := by simp [weight,hp.1,hp.2]
  obtain ⟨c1,c2,c3,c4⟩ := cuts h hd
  norm_num [cut, quad, h0] at c1 c2 c3 c4
  have hf := forced_signs
    (band_of h a b 1 _ (by norm_num) (by norm_num))
    (band_of h a b 2 _ (by norm_num) (by norm_num))
    (band_of h a b 3 _ (by norm_num) (by norm_num))
    (band_of h a b 4 _ (by norm_num) (by norm_num))
    (band_of h a b 5 _ (by norm_num) (by norm_num))
    (band_of h a b 6 _ (by norm_num) (by norm_num))
    (by linarith only [c1]) (by linarith only [c2])
    (by linarith only [c3]) (by linarith only [c4])
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := hf
  exact ⟨weight_neg h e1, weight_neg h e2, weight_neg h e3,
    weight_pos h e4, weight_pos h e5, weight_pos h e6⟩

end Renewal
