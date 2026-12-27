import Responses
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Interval means disappear into three scalar upper bounds per test.
This step preserves the entire vector of standardized loadings. -/

noncomputable section
namespace Panel
open Finset

variable {ι : Type}

def raw (B : Box ι) (p : ℝ) (i : ι) : ℝ :=
  min 1 (min (B.b i / p) ((1-B.a i)/(1-p)))

def sigma (p : ℝ) := Real.sqrt (p*(1-p))
def cap (B : Box ι) (p : ℝ) (i : ι) := sigma p * raw B p i
def loading (p : ℝ) (q : Rates ι) (i : ι) := sigma p * q.gap i
def products (x : ι → ℝ) (i j : ι) := x i * x j

variable {B : Box ι} {p : ℝ} {x : ι → ℝ}

theorem sigma_pos (hp : Inside p) : 0 < sigma p :=
  Real.sqrt_pos.mpr (mul_pos hp.1 (sub_pos.mpr hp.2))

theorem sigma_sq (hp : Inside p) : sigma p * sigma p = p*(1-p) :=
  Real.mul_self_sqrt (mul_pos hp.1 (sub_pos.mpr hp.2)).le

theorem raw_pos (h : Regular B) (hp : Inside p) (i : ι) : 0 < raw B p i :=
  lt_min zero_lt_one (lt_min (div_pos (h.roomR i) hp.1)
    (div_pos (sub_pos.mpr (h.roomL i)) (sub_pos.mpr hp.2)))

theorem cap_pos (h : Regular B) (hp : Inside p) (i : ι) : 0 < cap B p i :=
  mul_pos (sigma_pos hp) (raw_pos h hp i)

theorem raw_iff (B : Box ι) (hp : Inside p) (i : ι) (d : ℝ) :
    d ≤ raw B p i ↔ d ≤ 1 ∧ d*p ≤ B.b i ∧ d*(1-p) ≤ 1-B.a i := by
  rw [raw,le_min_iff,le_min_iff,le_div_iff₀ hp.1,le_div_iff₀ (sub_pos.mpr hp.2)]

theorem raw_need (B : Box ι) (hp : Inside p) (q : Rates ι) (i : ι)
    (h : B.a i ≤ q.avg p i ∧ q.avg p i ≤ B.b i) : q.gap i ≤ raw B p i := by
  rw [raw_iff B hp]
  unfold Rates.avg at h
  unfold Rates.gap
  exact ⟨by linarith [q.one i,q.zero i],by linarith [q.zero i],by linarith [q.one i]⟩

theorem raw_lift (h : Regular B) (hp : Inside p) (h0 : ∀ i, 0 < x i)
    (hx : ∀ i, x i ≤ raw B p i) :
    ∃ q : Rates ι, q.gap = x ∧ ∀ i, B.a i ≤ q.avg p i ∧ q.avg p i ≤ B.b i := by
  let r (i : ι) := max 0 (B.a i - p*x i)
  have hr (i : ι) : r i + x i ≤ 1 := by
    obtain ⟨h1,_,hc⟩ := (raw_iff B hp i _).mp (hx i)
    exact add_le_of_le_sub_right (max_le (by linarith) (by linarith))
  let q : Rates ι := ⟨r,fun i => r i + x i,fun _ => le_max_left _ _,hr,
    fun i => lt_add_of_pos_right _ (h0 i)⟩
  refine ⟨q,funext fun i => add_sub_cancel_left _ _,fun i => ?_⟩
  have hm : q.avg p i = r i + p*x i := by simp only [q,Rates.avg]; ring
  rw [hm]
  have hu := ((raw_iff B hp i _).mp (hx i)).2.1
  exact ⟨sub_le_iff_le_add.mp (le_max_right _ _),add_le_of_le_sub_right
    (max_le (by linarith) (by linarith [h.order i]))⟩

theorem loading_pos (hp : Inside p) (q : Rates ι) (i : ι) : 0 < loading p q i :=
  mul_pos (sigma_pos hp) (sub_pos.mpr (q.oriented i))

theorem loading_eq (hp : Inside p) (q : Rates ι) :
    products (loading p q) = fun i j => p*(1-p)*q.gap i*q.gap j := by
  funext i j
  unfold products loading
  rw [← sigma_sq hp]
  ring

variable [Fintype ι] [DecidableEq ι]

theorem loading_iff (h : Regular B) (hp : Inside p) :
    (∃ q, Matches B p q ∧ loading p q = x) ↔
    (∀ i, 0 < x i) ∧ (∀ i, x i ≤ cap B p i) ∧ Between B (products x) := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨ha,hb⟩ := (match_iff h p q).mp hq
    rw [loading_eq hp]
    exact ⟨loading_pos hp q,fun i =>
      mul_le_mul_of_nonneg_left (raw_need B hp q i (ha i)) (sigma_pos hp).le,hb⟩
  · rintro ⟨h0,hx,hb⟩
    have hs := sigma_pos hp
    obtain ⟨q,hq,hm⟩ := raw_lift h hp (fun i => div_pos (h0 i) hs)
      (fun i => (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact hx i))
    have he : loading p q = x := by
      funext i; rw [loading,hq]; exact mul_div_cancel₀ _ hs.ne'
    rw [← he,loading_eq hp] at hb
    exact ⟨q,(match_iff h p q).mpr ⟨hm,hb⟩,he⟩

end Panel
