import Lobatto

/-! Evaluation of cubic certificates and exact support defects. -/
open Set
noncomputable section
namespace Moment

def high (W : Window) (f : ℝ → ℝ) (z : ℝ) := avg (gauss W z) f
def low (W : Window) (f : ℝ → ℝ) (z : ℝ) := avg (lobatto W z) f

def square (W : Window) (z x : ℝ) := (x^2-z*x-W.v)^2
def pinned (W : Window) (z x : ℝ) := (x+W.a)*(W.b-x)*(x-mid W z)^2

structure Control (W : Window) (f : ℝ → ℝ) (κ : ℝ) : Prop where
  pos : 0 < κ
  cont : ContinuousOn f (Icc (-W.a) W.b)
  up : ∀ {z M}, Slice W z M → avg M f + κ*avg M (square W z) ≤ high W f z
  down : ∀ {z M}, Slice W z M → low W f z + κ*avg M (pinned W z) ≤ avg M f

variable {W : Window} {z κ : ℝ} {M N : Law} {f g : ℝ → ℝ}

theorem cubic_same (hM : Slice W z M) (hN : Slice W z N) (hf : cubic f) :
    avg M f = avg N f := by
  obtain ⟨A,B,C,D,he⟩ := hf
  rw [cubic_eval hM _ _ _ _ he,cubic_eval hN _ _ _ _ he]

theorem analytic_control (W : Window) (F : Jet (-W.a) W.b)
    (hp : 0 < κ) (hn : ∀ y ∈ Icc (-W.a) W.b, F.j y ≤ -24*κ) :
    Control W F.f κ := by
  refine ⟨hp,fun y hy => (F.d1 y hy).continuousAt.continuousWithinAt,?_,?_⟩
  · intro z M h
    have hz := feasible_band h
    obtain ⟨ha,hb⟩ := (band_pairs W z).mp hz
    have ho := pq_order W z
    obtain ⟨P,cp,pa,pb,hu⟩ := majorant F hn ⟨ha,ho.le.trans hb⟩ ⟨ha.trans ho.le,hb⟩ ho
    have e : high W F.f z = avg M P := by
      rw [cubic_same h (gauss_slice hz) cp,high,gauss_value,gauss_value,pa,pb]
    rw [e,← avg_smul,← avg_add]
    apply avg_mono h.toFits
    intro x hx
    rw [square,← product_rule]
    exact hu x hx
  · intro z M h
    have hz := feasible_band h
    obtain ⟨P,cp,pa,pt,pb,hl⟩ := minorant F hn (mid_in hz)
    have e : low W F.f z = avg M P := by
      rw [cubic_same h (lobatto_slice hz) cp,low,lobatto_value,lobatto_value,pa,pt,pb]
    rw [e,← avg_smul,← avg_add]
    apply avg_mono h.toFits
    intro x hx
    simpa only [pinned,sub_neg_eq_add] using hl x hx

theorem nonneg_pin (W : Window) (z x : ℝ) (hx : x ∈ Icc (-W.a) W.b) :
    0 ≤ pinned W z x :=
  mul_nonneg (mul_nonneg (by linarith [hx.1]) (sub_nonneg.mpr hx.2)) (sq_nonneg _)

theorem slice_bounds (hf : Control W f κ) (h : Slice W z M) :
    low W f z ≤ avg M f ∧ avg M f ≤ high W f z := by
  have lo := mul_nonneg hf.pos.le (avg_nn h.toFits (nonneg_pin W z))
  have hi := mul_nonneg hf.pos.le
    (avg_nn h.toFits (f := square W z) (fun _ _ => sq_nonneg _))
  constructor <;> linarith [hf.up h,hf.down h]

theorem agrees (h : Fits W M) (he : ∀ i, 0 < M.w i → f (M.x i) = g (M.x i)) :
    avg M f = avg M g := by
  apply Finset.sum_congr rfl
  intro i _
  rcases (h.nn i).eq_or_lt with hi|hi
  · simp [← hi]
  · rw [he i hi]

theorem pin_zero (h : Slice W z M) :
    avg M (pinned W z) = 0 ↔
    ∀ i, 0 < M.w i → M.x i = -W.a ∨ M.x i = W.b ∨ M.x i = mid W z := by
  rw [avg_zero h.toFits (nonneg_pin W z)]
  simp only [pinned,mul_eq_zero,sq_eq_zero_iff,sub_eq_zero,add_eq_zero_iff_eq_neg,
    or_assoc,eq_comm (a := W.b)]

theorem square_zero (h : Slice W z M) :
    avg M (square W z) = 0 ↔
    ∀ i, 0 < M.w i → M.x i = p W z ∨ M.x i = q W z := by
  rw [avg_zero h.toFits (f := square W z) (fun _ _ => sq_nonneg _)]
  simp only [square,← product_rule,sq_eq_zero_iff,mul_eq_zero,sub_eq_zero]

theorem top_unique (h : Slice W z M) (he : avg M (square W z) = 0) (f : ℝ → ℝ) :
    avg M f = high W f z := by
  let s := (f (q W z)-f (p W z))/(q W z-p W z)
  let P := fun x => f (p W z)+s*(x-p W z)
  have hc : cubic P := ⟨f (p W z)-s*p W z,s,0,0,by intro x;unfold P;ring⟩
  have ha : P (p W z) = f (p W z) := by simp [P]
  have hb : P (q W z) = f (q W z) := by
    unfold P s
    rw [div_mul_cancel₀ _ (sub_pos.mpr (pq_order W z)).ne',add_sub_cancel]
  have hh : avg M f = avg M P := by
    apply agrees h.toFits
    intro i hi
    rcases (square_zero h).mp he i hi with e|e
    · rw [e,ha]
    · rw [e,hb]
  rw [hh,cubic_same h (gauss_slice (feasible_band h)) hc,high,gauss_value,gauss_value,ha,hb]

theorem bottom_unique (h : Slice W z M) (he : avg M (pinned W z) = 0) (f : ℝ → ℝ) :
    avg M f = low W f z := by
  let t := mid W z
  obtain ⟨hl,hu⟩ := mid_in (feasible_band h)
  let B := (f t-f (-W.a))/(t+W.a)
  let C := (f W.b-f (-W.a)-B*(W.b+W.a))/((W.b+W.a)*(W.b-t))
  let P := fun x => f (-W.a)+B*(x+W.a)+C*((x+W.a)*(x-t))
  have hc : cubic P := ⟨f (-W.a)+B*W.a-C*W.a*t,B+C*(W.a-t),C,0,by intro x;unfold P;ring⟩
  have ha : P (-W.a) = f (-W.a) := by simp [P]
  have ht : P (mid W z) = f (mid W z) := by
    change P t = f t
    have h1 : 0 < t+W.a := by unfold t;linarith
    unfold P
    rw [sub_self,mul_zero,mul_zero,add_zero]
    unfold B
    rw [div_mul_cancel₀ _ h1.ne',add_sub_cancel]
  have hb : P W.b = f W.b := by
    have h2 : 0 < (W.b+W.a)*(W.b-t) := mul_pos (add_pos W.pb W.pa) (sub_pos.mpr hu)
    unfold P C
    rw [div_mul_cancel₀ _ h2.ne']
    ring
  have hh : avg M f = avg M P := by
    apply agrees h.toFits
    intro i hi
    rcases (pin_zero h).mp he i hi with e|e|e
    · rw [e,ha]
    · rw [e,hb]
    · rw [e,ht]
  rw [hh,cubic_same h (lobatto_slice (feasible_band h)) hc,low,
    lobatto_value,lobatto_value,ha,ht,hb]

theorem top_eq (hf : Control W f κ) (h : Slice W z M) :
    avg M f = high W f z ↔ ∀ i, 0 < M.w i → M.x i = p W z ∨ M.x i = q W z := by
  rw [← square_zero h]
  refine ⟨fun he => ?_,fun he => top_unique h he f⟩
  have hl := avg_nn h.toFits (f := square W z) (fun _ _ => sq_nonneg _)
  apply le_antisymm _ hl
  apply nonpos_of_mul_nonpos_right _ hf.pos
  linarith [hf.up h]

theorem bottom_eq (hf : Control W f κ) (h : Slice W z M) :
    avg M f = low W f z ↔
      ∀ i, 0 < M.w i → M.x i = -W.a ∨ M.x i = W.b ∨ M.x i = mid W z := by
  rw [← pin_zero h]
  refine ⟨fun he => ?_,fun he => bottom_unique h he f⟩
  apply le_antisymm _ (avg_nn h.toFits (nonneg_pin W z))
  apply nonpos_of_mul_nonpos_right _ hf.pos
  linarith [hf.down h]
end Moment
