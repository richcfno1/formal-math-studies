import Formula

/-! Mixing complete response types preserves the observed law, with the defier
mass and event probability interpolating at the same rate. -/

noncomputable section
namespace IV
open Finset

variable {n : ℕ}


def blend (a u v : ℝ) := (1-a)*u + a*v

def combine (a : ℝ) (p q : Marg n) : Marg n := fun i => blend a (p i) (q i)

def pair (a : ℝ) (p q : Tab n) : Tab n := fun i => combine a (p i) (q i)

def mix (a : ℝ) (w v : Law n) : Law n :=
  ⟨pair a w.C v.C,pair a w.F v.F,pair a w.N v.N,pair a w.A v.A⟩

def restrict (o : Data n) (l h : ℝ) : Data n := { o with lo := l, hi := h }

def share (w : Law n) := total (row w.F)

variable {o : Data n} {w v : Law n} {a l h s t : ℝ}

theorem blend_le {x y z : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (hx : x ≤ z) (hy : y ≤ z) :
    blend a x y ≤ z := by
  unfold blend
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb),mul_le_mul_of_nonneg_left hy ha]

theorem blend_ge {x y z : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (hx : z ≤ x) (hy : z ≤ y) :
    z ≤ blend a x y := by
  unfold blend
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb),mul_le_mul_of_nonneg_left hy ha]

theorem blend_exists {x y z : ℝ} (hx : x ≤ z) (hy : z ≤ y) :
    ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ blend a x y = z := by
  rcases (hx.trans hy).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by simp [blend]; linarith⟩
  have hp := sub_pos.mpr h
  refine ⟨(z-x)/(y-x),div_nonneg (sub_nonneg.mpr hx) hp.le,
    (div_le_iff₀ hp).mpr (by linarith),?_⟩
  unfold blend
  linarith [div_mul_cancel₀ (z-x) hp.ne']

theorem blend_total (a : ℝ) (p q : Marg n) :
    total (combine a p q) = blend a (total p) (total q) := by
  simp only [total, combine, blend, sum_add_distrib, mul_sum]

theorem blend_pre (a : ℝ) (p q : Marg n) (k : ℕ) :
    pre (combine a p q) k = blend a (pre p k) (pre q k) := by
  simp only [pre, combine, blend,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem combine_sub (a : ℝ) (p q r : Marg n) :
    combine a (p-q) (p-r) = p - combine a q r := by
  funext i
  simp only [combine,blend,Pi.sub_apply]; ring

theorem pair_nn {p q : Tab n} (ha : 0 ≤ a) (hb : a ≤ 1) (hp : Nonneg p) (hq : Nonneg q) :
    Nonneg (pair a p q) := fun i j => blend_ge ha hb (hp i j) (hq i j)

theorem pair_row (a : ℝ) (p q : Tab n) : row (pair a p q) = combine a (row p) (row q) :=
  funext fun i => blend_total a (p i) (q i)

theorem pair_col (a : ℝ) (p q : Tab n) : col (pair a p q) = combine a (col p) (col q) :=
  pair_row a (trans p) (trans q)

theorem pair_loss (a : ℝ) (p q : Tab n) (d : Rule n) :
    loss d (pair a p q) = blend a (loss d p) (loss d q) := by
  simp only [loss,pair,blend_pre,blend,mul_sum,sum_add_distrib]

theorem mix_share (a : ℝ) (w v : Law n) : share (mix a w v) = blend a (share w) (share v) := by
  simp only [mix,share,pair_row,blend_total]

theorem mix_cost (a : ℝ) (w v : Law n) (d : Rule n) :
    cost d (mix a w v) = blend a (cost d w) (cost d v) := by
  simp only [mix,cost,pair_loss,blend]
  ring

theorem Valid.rewindow (ho : Valid o) (l h : ℝ) : Valid (restrict o l h) :=
  ⟨ho.R,ho.r,ho.S,ho.s,ho.arm0,ho.arm1⟩

theorem Fits.rewindow (hw : Fits (restrict o s t) w) (hl : l ≤ share w) (hh : share w ≤ h) :
    Fits (restrict o l h) w := ⟨hw.c,hw.f,hw.nvr,hw.alw,hw.cR,hw.fr,hw.cS,hw.fs,hl,hh⟩

theorem mix_fits (hw : Fits o w) (hv : Fits o v) (ha : 0 ≤ a) (hb : a ≤ 1) :
    Fits o (mix a w v) := by
  have hl : o.lo ≤ share (mix a w v) := by
    rw [mix_share]; exact blend_ge ha hb hw.lo hv.lo
  have hh : share (mix a w v) ≤ o.hi := by
    rw [mix_share]; exact blend_le ha hb hw.hi hv.hi
  refine ⟨pair_nn ha hb hw.c hv.c,pair_nn ha hb hw.f hv.f,pair_nn ha hb hw.nvr hv.nvr,
    pair_nn ha hb hw.alw hv.alw,?_,?_,?_,?_,hl,hh⟩
  · simp only [mix,pair_row,hw.cR,hv.cR,combine_sub]
  · simp only [mix,pair_row,hw.fr,hv.fr,combine_sub]
  · simp only [mix,pair_col,hw.cS,hv.cS,combine_sub]
  · simp only [mix,pair_col,hw.fs,hv.fs,combine_sub]

end IV
