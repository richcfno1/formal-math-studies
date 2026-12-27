import Comparison

/-! Connecting the gap formulation to the ordinary dynamical system.
The stroboscopic return uses actual high and low Beverton–Holt maps.
Every strictly positive initial state converges at the same phase. -/

namespace Season
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {n k a b s : ℕ} {i j : ZMod m}
  {g h : ZMod m → ℕ} {r A t : ℝ}

open Filter Topology

def leg (r A : ℝ) (g : ZMod m → ℕ) (i : ZMod m) (x : ℝ) : ℝ :=
  step (1/r) (capacity r A 1) ((step (1/r) (capacity r A 0))^[g i-1] x)

def journey (r A : ℝ) (g : ZMod m → ℕ) (i : ZMod m) : ℕ → ℝ → ℝ
  | 0 => id
  | k+1 => leg r A g i ∘ journey r A g (i+1) k

def cycle (r A : ℝ) (g : ZMod m → ℕ) (i : ZMod m) : ℝ → ℝ :=
  journey r A g i m

theorem step_domain (ha : Level r A) {z u : ℝ} (hz : z<A) (hu : u≤1) : r*z+u<A := by
  have hh := (div_lt_iff₀ (sub_pos.mpr ha.1.2)).mp ha.2
  linarith [mul_lt_mul_of_pos_left hz ha.1.1]

theorem damped (ha : Level r A) {z : ℝ} (hz : z<A) (k : ℕ) :
    r^k*z<A ∧ (step (1/r) (capacity r A 0))^[k] (stock A z) = stock A (r^k*z) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih.2,to_step ha ih.1 zero_le_one,pow_succ',mul_assoc,add_zero]
    exact ⟨by simpa using step_domain ha ih.1 zero_le_one,rfl⟩

theorem leg_formula (ha : Level r A) (hg : Timing g n) {z : ℝ} (hz : z<A) (i : ZMod m) :
    1+r^(g i)*z<A ∧ leg r A g i (stock A z)=stock A (1+r^(g i)*z) := by
  have hl := damped ha hz (g i-1)
  have hi := step_domain ha hl.1 (le_refl (1:ℝ))
  rw [leg,hl.2,to_step ha hl.1 le_rfl]
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (hg.1 i),add_comm _ (1:ℝ)] at hi ⊢
  exact ⟨hi,rfl⟩

theorem journey_formula (ha : Level r A) (hg : Timing g n) {z : ℝ} (hz : z<A)
    (i : ZMod m) (k : ℕ) :
    history r g i k + r^(lag g i k)*z<A ∧
    journey r A g i k (stock A z)=stock A (history r g i k + r^(lag g i k)*z) := by
  induction k generalizing i with
  | zero => simpa [journey,history] using hz
  | succ k ih =>
    have hl := ih (i+1)
    rw [journey,Function.comp_apply,hl.2,history_step,lag_succ,pow_add]
    have he : 1+r^(g i)*history r g (i+1) k+r^(g i)*r^(lag g (i+1) k)*z =
        1+r^(g i)*(history r g (i+1) k+r^(lag g (i+1) k)*z) := by ring
    rw [he]
    exact leg_formula ha hg hl.1 i

theorem one_cycle (ha : Level r A) (hg : Timing g n) {z : ℝ} (hz : z<A) (i : ZMod m) :
    pulse r g i+r^n*(z-pulse r g i)<A ∧
    cycle r A g i (stock A z)=stock A (pulse r g i+r^n*(z-pulse r g i)) := by
  have he := journey_formula ha hg hz i m
  have hh := orbit_iter (pulse_orbit ha.1 hg) i m
  rw [lag_period hg,ZMod.natCast_self,add_zero] at hh
  rw [lag_period hg] at he
  rw [show pulse r g i+r^n*(z-pulse r g i)=history r g i m+r^n*z by linarith]
  exact he

theorem cycle_iterations (ha : Level r A) (hg : Timing g n) {z : ℝ} (hz : z<A)
    (i : ZMod m) (k : ℕ) :
    pulse r g i+(r^n)^k*(z-pulse r g i)<A ∧
    (cycle r A g i)^[k] (stock A z)=stock A (pulse r g i+(r^n)^k*(z-pulse r g i)) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih.2]
    have ht := one_cycle ha hg ih.1 i
    rw [pow_succ',mul_assoc (r^n)]
    simpa only [add_sub_cancel_left] using ht

theorem attractor (ha : Level r A) (hg : Timing g n) (i : ZMod m) {x : ℝ} (hx : 0<x) :
    Tendsto (fun k : ℕ => (cycle r A g i)^[k] x) atTop (𝓝 (stock A (pulse r g i))) := by
  let z := A-1/x
  have hz : z<A := sub_lt_self _ (one_div_pos.mpr hx)
  have he : x=stock A z := by simp [stock,z]
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_pos ha.1.1 n).le
    (sub_pos.mp (denominator ha.1 hg))
  have hp : Tendsto (fun k : ℕ => A-(pulse r g i+(r^n)^k*(z-pulse r g i))) atTop
      (𝓝 (A-pulse r g i)) := by
    simpa using (tendsto_const_nhds (x := A)).sub ((tendsto_const_nhds (x := pulse r g i)).add
      (hh.mul_const (z-pulse r g i)))
  rw [he]
  simp_rw [fun k => (cycle_iterations ha hg hz i k).2]
  exact (tendsto_const_nhds (x := (1:ℝ))).div hp
    (sub_pos.mpr ((pulse_bounds ha.1 hg i).2.trans_lt ha.2)).ne'

theorem scale_step (R K x : ℝ) {B : ℝ} (hb : 0<B) :
    step R (B*K) (B*x) = B * step R K x := by
  have he : B*K+(R-1)*(B*x) = B*(K+(R-1)*x) := by ring
  have hu : R*(B*K)*(B*x) = B*(B*(R*K*x)) := by ring
  rw [step,step,he,hu,mul_div_mul_left _ _ hb.ne',mul_div_assoc]

theorem all_capacities (hr : Rate r) {L H : ℝ} (hl : 0<L) (hu : L<H) :
    ∃ A B : ℝ, Level r A ∧ 0<B ∧ B*capacity r A 0=L ∧ B*capacity r A 1=H := by
  let U := 1/(1-r)
  let A := U*H/(H-L)
  have hp : 0<U := ceiling_pos hr
  have hd := sub_pos.mpr hu
  have hh : 0<H := hl.trans hu
  have hz : U<A := (lt_div_iff₀ hd).mpr (by linarith [mul_pos hp hl])
  have hw := hp.trans hz
  refine ⟨A,A*L,⟨hr,hz⟩,mul_pos hw hl,?_,?_⟩
  · simp only [capacity,zero_div,sub_zero]
    field_simp
  · change A*L*(1/(A-U))=H
    rw [← mul_div_assoc,mul_one,div_eq_iff (sub_pos.mpr hz).ne']
    have h₁ : A*(H-L)=U*H := div_mul_cancel₀ _ hd.ne'
    linarith


end
end Season
