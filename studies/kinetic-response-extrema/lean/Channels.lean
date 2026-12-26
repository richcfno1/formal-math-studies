import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Finset Real
open scoped Classical
noncomputable section
namespace Kinetic
variable {I : Type*} [Fintype I]

structure Setup (I : Type*) where
  lo : ℝ
  hi : ℝ
  cap : ℝ
  f : I → ℝ
  low : 0 < lo
  gap : lo < hi
  pos : 0 < cap
  inner : ∀ i, 0 < f i ∧ f i < 1

structure Channel where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ

def Positive (W : I → Channel) : Prop :=
  ∀ i, 0 < (W i).A ∧ 0 < (W i).B ∧ 0 < (W i).C ∧ 0 < (W i).D

def prob (P : I → ℝ) : Prop := (∀ i, 0 < P i) ∧ ∑ i, P i = 1

def low (s : Setup I) (t : ℝ) := 1 + t * s.lo
def high (s : Setup I) (t : ℝ) := 1 + t * s.hi
def mid (s : Setup I) (t : ℝ) (i : I) :=
  (1 - s.f i) * low s t + s.f i * high s t

def drive (s : Setup I) (t : ℝ) :=
  t * s.cap * (low s t * s.hi - high s t * s.lo)

def inward (s : Setup I) (W : I → Channel) (t : ℝ) (i : I) :=
  mid s t i * (W i).C - low s t * (W i).A

def outward (s : Setup I) (W : I → Channel) (t : ℝ) (i : I) :=
  high s t * (W i).B - mid s t i * (W i).D

def Balanced (s : Setup I) (W : I → Channel) (t : ℝ) : Prop :=
  (∀ i, inward s W t i = outward s W t i) ∧ ∑ i, inward s W t i = drive s t

def Fits (s : Setup I) (W : I → Channel) : Prop :=
  Positive W ∧ ∀ t, 0 ≤ t → Balanced s W t

def branch (f u v : ℝ) : Channel :=
  let C := u / f
  let D := v / (1 - f)
  ⟨(1 - f) * (C + D), f * (C + D), C, D⟩

def build (s : Setup I) (P Q : I → ℝ) (i : I) :=
  branch (s.f i) (s.cap * P i) (s.cap * Q i)

def left (s : Setup I) (W : I → Channel) (i : I) := s.f i * (W i).C / s.cap
def right (s : Setup I) (W : I → Channel) (i : I) := (1 - s.f i) * (W i).D / s.cap

section Algebra
omit [Fintype I]
variable {s : Setup I} {t : ℝ}

theorem lo_pos (s : Setup I) (ht : 0 ≤ t) : 0 < low s t :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht s.low.le)

theorem hi_pos (s : Setup I) (ht : 0 ≤ t) : 0 < high s t :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (s.low.trans s.gap).le)

theorem mid_pos (s : Setup I) (ht : 0 ≤ t) (i : I) : 0 < mid s t i :=
  add_pos (mul_pos (sub_pos.mpr (s.inner i).2) (lo_pos s ht))
    (mul_pos (s.inner i).1 (hi_pos s ht))

theorem drive_eq (s : Setup I) (t : ℝ) :
    drive s t = s.cap * (high s t - low s t) := by
  unfold drive low high
  ring

theorem recover_left (s : Setup I) (P Q : I → ℝ) : left s (build s P Q) = P := by
  funext i
  have h := (s.inner i).1
  have k := s.pos
  simp only [left, build, branch]
  field_simp

theorem recover_right (s : Setup I) (P Q : I → ℝ) : right s (build s P Q) = Q := by
  funext i
  have h := sub_pos.mpr (s.inner i).2
  have k := s.pos
  simp only [right, build, branch]
  field_simp

theorem branch_current {f : ℝ} (hf : 0 < f) (hg : f < 1) (a b u v : ℝ) :
    let ch := branch f u v
    let m := (1 - f) * a + f * b
    m * ch.C - a * ch.A = b * u - a * v ∧
    b * ch.B - m * ch.D = b * u - a * v := by
  have h := sub_pos.mpr hg
  simp only [branch]
  constructor <;> field_simp <;> ring

theorem build_current (s : Setup I) (P Q : I → ℝ) (t : ℝ) (i : I) :
    inward s (build s P Q) t i = high s t * (s.cap * P i) - low s t * (s.cap * Q i) ∧
    outward s (build s P Q) t i = high s t * (s.cap * P i) - low s t * (s.cap * Q i) :=
  branch_current (s.inner i).1 (s.inner i).2 _ _ _ _

theorem solve_channel {a b f : ℝ} {w : Channel} (hab : a ≠ b)
    (h0 : w.C - w.A = w.B - w.D)
    (h1 : ((1 - f) * a + f * b) * w.C - a * w.A =
      b * w.B - ((1 - f) * a + f * b) * w.D) :
    w.A = (1 - f) * (w.C + w.D) ∧ w.B = f * (w.C + w.D) := by
  have H : (a - b) * (w.B - f * (w.C + w.D)) = 0 := by
    linear_combination h1 - a * h0
  have hh := (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hab)
  constructor <;> nlinarith

end Algebra

variable {s : Setup I} {P Q : I → ℝ} {W : I → Channel}

theorem build_positive (s : Setup I) (hp : prob P) (hq : prob Q) : Positive (build s P Q) := by
  intro i
  have hf := (s.inner i).1
  have hg := sub_pos.mpr (s.inner i).2
  have h := hp.1 i
  have h' := hq.1 i
  have hk := s.pos
  simp only [build, branch]
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem total_current (s : Setup I) (P Q : I → ℝ) (t : ℝ) :
    (∑ i, inward s (build s P Q) t i) =
    high s t * (s.cap * ∑ i, P i) - low s t * (s.cap * ∑ i, Q i) := by
  simp only [(fun i => (build_current s P Q t i).1), sum_sub_distrib, mul_sum]

theorem build_fits (s : Setup I) (hp : prob P) (hq : prob Q) :
    Fits s (build s P Q) := by
  refine ⟨build_positive s hp hq, fun t _ => ⟨fun i => ?_, ?_⟩⟩
  · exact (build_current s P Q t i).1.trans (build_current s P Q t i).2.symm
  · rw [total_current, hp.2, hq.2, drive_eq]
    ring

theorem rebuild (h0 : Balanced s W 0) (h1 : Balanced s W 1) :
    build s (left s W) (right s W) = W := by
  funext i
  have hh := solve_channel (w := W i) (f := s.f i) (a := low s 1) (b := high s 1)
    (by unfold low high; linarith [s.gap])
    (by simpa [inward, outward, mid, low, high] using h0.1 i) (h1.1 i)
  have hf := (s.inner i).1
  have hg := sub_pos.mpr (s.inner i).2
  have hk := s.pos
  have hc : s.cap * left s W i / s.f i = (W i).C := by unfold left; field_simp
  have hd : s.cap * right s W i / (1 - s.f i) = (W i).D := by unfold right; field_simp
  simp only [build, branch, hc, hd, ← hh.1, ← hh.2]


theorem allocation_sums (h0 : Balanced s W 0) (h1 : Balanced s W 1) :
    (∑ i, left s W i) = 1 ∧ (∑ i, right s W i) = 1 := by
  have u := h0.2
  have v := h1.2
  rw [← rebuild h0 h1, total_current, drive_eq] at u v
  simp only [low, high, zero_mul, add_zero, one_mul] at u v
  have he : (∑ i, left s W i) = ∑ i, right s W i := by
    apply mul_left_cancel₀ s.pos.ne'
    linarith only [u]
  rw [← he] at v ⊢
  have ha : (s.hi - s.lo) * s.cap * ((∑ i, left s W i) - 1) = 0 := by
    linarith only [v]
  have hb := (mul_eq_zero.mp ha).resolve_left
    (mul_pos (sub_pos.mpr s.gap) s.pos).ne'
  exact ⟨sub_eq_zero.mp hb, sub_eq_zero.mp hb⟩

theorem allocated (hw : Positive W) (h0 : Balanced s W 0) (h1 : Balanced s W 1) :
    prob (left s W) ∧ prob (right s W) := by
  obtain ⟨hl, hr⟩ := allocation_sums h0 h1
  exact ⟨⟨fun i => div_pos (mul_pos (s.inner i).1 (hw i).2.2.1) s.pos, hl⟩,
    ⟨fun i => div_pos (mul_pos (sub_pos.mpr (s.inner i).2) (hw i).2.2.2) s.pos, hr⟩⟩

theorem two_tests : Fits s W ↔ Positive W ∧ Balanced s W 0 ∧ Balanced s W 1 := by
  refine ⟨fun h => ⟨h.1, h.2 _ le_rfl, h.2 _ zero_le_one⟩, ?_⟩
  rintro ⟨hw, h0, h1⟩
  obtain ⟨hp, hq⟩ := allocated hw h0 h1
  exact (rebuild h0 h1) ▸ build_fits s hp hq

theorem parametrization : Fits s W ↔
    ∃ P Q, prob P ∧ prob Q ∧ W = build s P Q := by
  constructor
  · intro h
    obtain ⟨hw, h0, h1⟩ := two_tests.mp h
    obtain ⟨hp, hq⟩ := allocated hw h0 h1
    exact ⟨_, _, hp, hq, (rebuild h0 h1).symm⟩
  · rintro ⟨P,Q,hp,hq,rfl⟩
    exact build_fits s hp hq

omit [Fintype I] in
theorem build_injective (s : Setup I) {R T : I → ℝ}
    (h : build s P Q = build s R T) : P = R ∧ Q = T := by
  exact ⟨by rw [← recover_left s P Q, h, recover_left],
    by rw [← recover_right s P Q, h, recover_right]⟩

end Kinetic
