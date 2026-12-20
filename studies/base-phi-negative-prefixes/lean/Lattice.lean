import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

noncomputable section
namespace Phi
open scoped Classical goldenRatio
open Real
local notation "τ" => (-ψ)


theorem tau_pos : 0 < τ := neg_pos.mpr goldenConj_neg
theorem tau_lt : τ < 1 := by linarith [neg_one_lt_goldenConj]
theorem sum_id : φ = τ+1 := by linarith [goldenRatio_add_goldenConj]
theorem tau_phi : τ*φ = 1 := by rw [neg_mul,goldenConj_mul_goldenRatio,neg_neg]
theorem phi_tau : φ*τ = 1 := by rw [mul_comm,tau_phi]
theorem tau_sq : τ^2 = 1-τ := by rw [neg_sq,goldenConj_sq];ring
theorem tau_hi : 3*τ < 2 := by nlinarith [tau_sq,tau_pos]
theorem tau_lo : 1 < 2*τ := by nlinarith [tau_sq,tau_lt,tau_pos]

/-- Real embeddings of one element of ℤ[φ]. -/
def Twin (x y : ℝ) : Prop := ∃ a b : ℤ, x=a+b*φ ∧ y=a+b*ψ

variable {x y z t u v : ℝ}

theorem Twin.int (a : ℤ) : Twin a a := ⟨a,0,by simp,by simp⟩
theorem Twin.zero : Twin 0 0 := by simpa using Twin.int 0
theorem Twin.one : Twin 1 1 := by simpa using Twin.int 1
theorem Twin.phi : Twin φ ψ := ⟨0,1,by simp,by simp⟩
theorem Twin.tau : Twin τ (-φ) := ⟨-1,1,by push_cast;linarith [sum_id],
  by push_cast;linarith [sum_id]⟩

theorem Twin.symm (h : Twin x y) : Twin y x := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨a+b,-b,by push_cast;linear_combination b * goldenRatio_add_goldenConj,
    by push_cast;linear_combination b * goldenRatio_add_goldenConj⟩

theorem Twin.add (h : Twin x y) (f : Twin z t) : Twin (x+z) (y+t) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := f
  exact ⟨a+c,b+d,by push_cast;ring,by push_cast;ring⟩

theorem Twin.sub (h : Twin x y) (f : Twin z t) : Twin (x-z) (y-t) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := f
  exact ⟨a-c,b-d,by push_cast;ring,by push_cast;ring⟩

theorem Twin.mul (h : Twin x y) (f : Twin z t) : Twin (x*z) (y*t) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := f
  exact ⟨a*c+b*d,a*d+b*c+b*d,by push_cast;linear_combination (b*d:ℝ)*goldenRatio_sq,
    by push_cast;linear_combination (b*d:ℝ)*goldenConj_sq⟩

theorem Twin.pow (h : Twin x y) (n : ℕ) : Twin (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact .one
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem Twin.eq_zero (h : Twin x y) (hx : x=0) : y=0 := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  by_cases hb : b=0
  · simpa [hb] using hx
  have hh := ((goldenRatio_irrational.intCast_mul hb).intCast_add a).ne_int 0
  exact (hh (by simpa)).elim

theorem Twin.unique (h : Twin x y) (f : Twin x t) : y=t :=
  sub_eq_zero.mp ((h.sub f).eq_zero (sub_self x))

theorem Twin.trace (h : Twin x y) : ∃ a : ℤ, x+y=a := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨2*a+b,by push_cast;linear_combination b*goldenRatio_add_goldenConj⟩

def atPhi (a : ℤ) := (a:ℝ)*φ - ⌊a*φ⌋
def atPsi (a : ℤ) := (a:ℝ)*ψ - ⌊a*φ⌋

theorem frac_twin (a : ℤ) : Twin (atPhi a) (atPsi a) :=
  ⟨-⌊a*φ⌋,a,by unfold atPhi;push_cast;ring,by unfold atPsi;push_cast;ring⟩

theorem frac_bounds (a : ℤ) : 0 ≤ atPhi a ∧ atPhi a < 1 :=
  ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem frac_strict {a : ℤ} (h : a≠0) : 0 < atPhi a := by
  unfold atPhi
  exact sub_pos.mpr ((Int.floor_le _).lt_of_ne ((goldenRatio_irrational.intCast_mul h).ne_int _).symm)

theorem Twin.frac (h : Twin x y) (hx : 0≤x) (hu : x<1) :
    ∃ a : ℤ, x=atPhi a ∧ y=atPsi a := by
  obtain ⟨u,a,rfl,rfl⟩ := h
  have he : ⌊a*φ⌋ = -u := Int.floor_eq_iff.mpr (by push_cast;constructor <;> linarith)
  exact ⟨a,by unfold atPhi;rw [he];push_cast;ring,by unfold atPsi;rw [he];push_cast;ring⟩

theorem frac_neg {a : ℤ} (h : a<0) : φ^2 ≤ atPsi a := by
  have hh : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
  have he : ⌊a*φ⌋ ≤ -2 := by
    have ht := Int.floor_le (a*φ)
    have : (⌊a*φ⌋:ℝ) < -1 := by nlinarith [one_lt_goldenRatio]
    have : ⌊a*φ⌋ < -1 := by exact_mod_cast this
    omega
  have hk : (⌊a*φ⌋:ℝ) ≤ -2 := by exact_mod_cast he
  unfold atPsi
  nlinarith [goldenRatio_sq,sum_id,goldenConj_neg]

theorem frac_pos {a : ℤ} (h : 0<a) : atPsi a ≤ -φ := by
  have hh : (1:ℝ) ≤ a := by exact_mod_cast (show 1≤a from h)
  have he : 1 ≤ ⌊a*φ⌋ := by
    have ht := Int.lt_floor_add_one (a*φ)
    have : (0:ℝ)<⌊a*φ⌋ := by nlinarith [one_lt_goldenRatio]
    have : (0:ℤ)<⌊a*φ⌋ := by exact_mod_cast this
    omega
  have hk : (1:ℝ) ≤ ⌊a*φ⌋ := by exact_mod_cast he
  unfold atPsi
  nlinarith [sum_id,goldenConj_neg]

theorem Twin.dichotomy (h : Twin x y) (hx : 0<x) (hu : x<1) :
    φ^2 ≤ y ∨ y ≤ -φ := by
  obtain ⟨a,rfl,rfl⟩ := h.frac hx.le hu
  rcases lt_trichotomy a 0 with h|rfl|h
  · exact Or.inl (frac_neg h)
  · simp [atPhi] at hx
  exact Or.inr (frac_pos h)

end Phi
