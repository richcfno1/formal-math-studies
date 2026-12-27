import Rounding

/-! A sharp second upper bound, conditional on a complete support with
unit edge capacities and a prescribed actual minimum degree. -/

namespace OddCut

noncomputable section

def cap (d : ℝ) : ℝ := d*(1-d)/6

def crown (d : ℝ) (i j : I) : ℝ :=
  if Near i j then d/2 else (1-d)/3

theorem five_certificate {d a p t b c r : ℝ}
    (hd : 0 < d) (hp : 0 < p) (ht : 0 < t) (hb : 0 < b) (hc : 0 < c)
    (hu : p+t=d) (hs : a+p+t+b+c=1)
    (h1 : r ≤ a*p) (h2 : r ≤ a*t) (h3 : r ≤ p*b) (h4 : r ≤ t*c) :
    r ≤ cap d ∧ (r = cap d →
      p = d/2 ∧ t = d/2 ∧ a = (1-d)/3 ∧ b = (1-d)/3 ∧ c = (1-d)/3) := by
  have identity :
      d*(d*(1-d)-6*r) = d*((a*p-r)+(a*t-r)) +
        4*(t*(p*b-r)+p*(t*c-r)) + (p-t)^2*(b+c) := by
    rw [← hu]
    linarith [congrArg (fun z => (p+t)^2*z) hs]
  have z1 := mul_nonneg hd.le (sub_nonneg.mpr h1)
  have z2 := mul_nonneg hd.le (sub_nonneg.mpr h2)
  have z3 := mul_nonneg ht.le (sub_nonneg.mpr h3)
  have z4 := mul_nonneg hp.le (sub_nonneg.mpr h4)
  have z5 := mul_nonneg (sq_nonneg (p-t)) (add_pos hb hc).le
  constructor
  · have hz : 0 ≤ d*(d*(1-d)-6*r) := by linarith
    have hn := nonneg_of_mul_nonneg_right hz hd
    unfold cap
    linarith
  · intro he
    have hz : d*(d*(1-d)-6*r) = 0 := by rw [he,cap];ring
    have hpt : p=t := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (show (p-t)^2*(b+c) = 0 by linarith)).resolve_right (add_pos hb hc).ne'))
    have e1 := (mul_eq_zero.mp (show d*(a*p-r)=0 by linarith)).resolve_left hd.ne'
    have e2 := (mul_eq_zero.mp (show t*(p*b-r)=0 by linarith)).resolve_left ht.ne'
    have e3 := (mul_eq_zero.mp (show p*(t*c-r)=0 by linarith)).resolve_left hp.ne'
    have eab : a=b := mul_left_cancel₀ hp.ne' (by linarith)
    have ebc : b=c := mul_left_cancel₀ hp.ne' (by rw [← hpt] at e3; linarith)
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ}
    {d r : ℝ} {a : V → I}

theorem complete_cap (h : RingModel w (full a) a d) (hd : 0 < low d)
    (x : V) (hx : avg w (full a x) = d) :
    distance w (full a) ≤ cap d ∧
    (distance w (full a) = cap d → size w a = crown d (a x)) := by
  let i := a x
  have hp (k : I) := hd.trans_le (mass_large h k)
  have hs := size_total h.prob a
  rw [around _ i] at hs
  rw [full_row] at hx
  have h2 := join_cap h (pv i)
  have h4 := join_cap h (pv (pv i))
  rw [nx_pv,mul_comm] at h2 h4
  have hh : 0 < d := by unfold low at hd; linarith
  obtain ⟨hle,he⟩ := five_certificate hh (hp (nx i)) (hp (pv i)) (hp (nx (nx i)))
    (hp (pv (pv i))) hx hs (join_cap h i) h2 (join_cap h (nx i)) h4
  refine ⟨hle,fun hz => ?_⟩
  obtain ⟨h1,h2',h3,h4',h5⟩ := he hz
  have hfar : ∀ j, ¬Near j j ∧ ¬Near j (nx (nx j)) ∧ ¬Near j (pv (pv j)) := by decide
  funext k
  change size w a k = crown d i k
  rcases five_places i k with rfl | rfl | rfl | rfl | rfl <;>
    simp only [crown, hfar, near_next, near_prev, ite_true, ite_false] <;> assumption

theorem six_cap (h : Fixed w A d r) (ht : 3 < 8*d) (hb : Binary A)
    (hn : Fintype.card V ≤ 6) : r ≤ cap d := by
  obtain ⟨hf,rfl,x,hx⟩ := h
  obtain ⟨a,ha⟩ := extend hf ht
  have hd : 0 < low d := by unfold low; linarith
  obtain rfl := small_full ha hd hb hn
  exact (complete_cap ha hd x hx).1

end
end OddCut
