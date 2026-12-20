import Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith

/-! # Monotonicity of a finite Shannon entropy maximizer

Averaging two comparable entries of inverted masses preserves their sum,
decreases every increasing test and strictly increases Shannon entropy.
-/

namespace MeetProjection

open Finset

/-- Isolate the contribution of two entries in a finite sum. -/
theorem sum_adjust_two {Ω : Type} [DecidableEq Ω] [Fintype Ω]
    (u v : Ω → ℝ) (z w : Ω) (hzw : z ≠ w)
    (heq : ∀ i, i ≠ z → i ≠ w → v i = u i) :
    (∑ i, v i) = (∑ i, u i) - (u z + u w) + (v z + v w) := by
  have hw : w ∈ (univ : Finset Ω).erase z := mem_erase.mpr ⟨hzw.symm, mem_univ w⟩
  have hrest : (∑ i ∈ (univ.erase z).erase w, v i) = ∑ i ∈ (univ.erase z).erase w, u i := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hiw, hiz⟩ := mem_erase.mp hi
    exact heq i (mem_erase.mp hiz).1 hiw
  rw [← add_sum_erase univ v (mem_univ z), ← add_sum_erase univ u (mem_univ z),
    ← add_sum_erase _ v hw, ← add_sum_erase _ u hw, hrest]
  linarith

/-- The strict midpoint inequality also applies when one mass is zero. -/
theorem entropy_pair_lt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) :
    Real.negMulLog x + Real.negMulLog y <
      Real.negMulLog ((x + y) / 2) + Real.negMulLog ((x + y) / 2) := by
  have hpos : (0 : ℝ) < 1 / 2 := one_half_pos
  have h := Real.strictConcaveOn_negMulLog.2
    (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) hne hpos hpos (add_halves 1)
  simp only [smul_eq_mul] at h
  rw [show (1 : ℝ) / 2 * x + 1 / 2 * y = (x + y) / 2 by ring] at h
  linarith

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Shannon entropy in natural units. -/
noncomputable def entropy (r : Finset ι → ℝ) : ℝ :=
  ∑ x, Real.negMulLog (r x)

/-- Optimality against downward mass transfers forces decreasing mass
along inclusions inside the prescribed support. -/
theorem optimum_falls (D : Finset (Finset ι)) (r : Finset ι → ℝ)
    (hr : ∀ x, 0 ≤ r x) (hs : ∀ x ∉ D, r x = 0)
    (ho : ∀ s : Finset ι → ℝ, (∀ x, 0 ≤ s x) → (∀ x ∉ D, s x = 0) →
      (∑ x, s x) = ∑ x, r x → Below s r → entropy s ≤ entropy r) :
    FallsOn D r := by
  refine ⟨hs, ?_⟩
  intro z hz w hw hwz
  by_contra! h
  have hzw : z ≠ w := fun e => h.ne' (congrArg r e)
  let m := (r z + r w) / 2
  let s (x : Finset ι) := if x = z ∨ x = w then m else r x
  have sz : s z = m := ite_eq_left (Or.inl rfl)
  have sw : s w = m := ite_eq_left (Or.inr rfl)
  have se (x) (hx : x ≠ z) (hy : x ≠ w) : s x = r x :=
    ite_eq_right (not_or.mpr ⟨hx, hy⟩)
  have hnn (x) : 0 ≤ s x := by
    unfold s
    split
    · exact div_nonneg (add_nonneg (hr z) (hr w)) (by norm_num)
    · exact hr x
  have hsupp (x) (hx : x ∉ D) : s x = 0 := by
    rw [se x (fun e => hx (e.symm ▸ hz)) (fun e => hx (e.symm ▸ hw)), hs x hx]
  have hsum : (∑ x, s x) = ∑ x, r x := by
    rw [sum_adjust_two r s z w hzw se, sz, sw, show m + m = r z + r w from add_halves _]
    exact sub_add_cancel _ _
  have hbelow : Below s r := by
    intro f _ hf
    rw [sum_adjust_two (fun x => r x * f x) (fun x => s x * f x) z w hzw
      (fun x hx hy => by rw [se x hx hy]), sz, sw]
    have hmul := mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (hf hwz))
    unfold m
    linarith
  have hopt := ho s hnn hsupp hsum hbelow
  unfold entropy at hopt
  rw [sum_adjust_two (fun x => Real.negMulLog (r x)) (fun x => Real.negMulLog (s x)) z w hzw
    (fun x hx hy => by rw [se x hx hy]), sz, sw] at hopt
  unfold m at hopt
  linarith [entropy_pair_lt (r z) (r w) (hr z) (hr w) h.ne']

end MeetProjection
