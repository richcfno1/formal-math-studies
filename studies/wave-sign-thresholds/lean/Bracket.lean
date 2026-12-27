import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interleaving finitely many open and closed bounds. -/
noncomputable section
namespace WaveGain
open Finset
open scoped Classical

def cmp (d : Prop) (x y : ℝ) := x ≤ y ∧ (d → x < y)

theorem cmp_refl (x : ℝ) : cmp False x x := ⟨le_rfl, False.elim⟩

theorem cmp_open {x y : ℝ} (d : Prop) (h : x < y) : cmp d x y := ⟨h.le, fun _ => h⟩

theorem cmp_trans {x y z : ℝ} {a b : Prop} (h : cmp a x y) (g : cmp b y z) :
    cmp (a ∨ b) x z := by
  refine ⟨h.1.trans g.1, ?_⟩
  rintro (ha|hb)
  · exact (h.2 ha).trans_le g.1
  · exact h.1.trans_lt (g.2 hb)

theorem cmp_mul {x y r : ℝ} {a : Prop} (hr : 0 < r) :
    cmp a (r*x) (r*y) ↔ cmp a x y := by
  simp only [cmp, mul_le_mul_iff_right₀ hr, mul_lt_mul_iff_right₀ hr]

theorem cmp_div {x y r : ℝ} {a : Prop} (hr : 0 < r) :
    cmp a x (y/r) ↔ cmp a (r*x) y := by
  rw [← cmp_mul hr, mul_div_cancel₀ _ hr.ne']

abbrev Ends := Finset (ℝ × Prop)

theorem bracket (A B : Ends) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, cmp (a.2 ∨ b.2) a.1 b.1) :
    ∃ x : ℝ, (∀ a ∈ A, cmp a.2 a.1 x) ∧ ∀ b ∈ B, cmp b.2 x b.1 := by
  obtain ⟨l,hl,hmax⟩ := exists_max_image A Prod.fst ha
  obtain ⟨r,hr,hmin⟩ := exists_min_image B Prod.fst hb
  rcases (h l hl r hr).1.eq_or_lt with e|e
  · refine ⟨r.1, ?_, ?_⟩
    · intro a h1
      exact ⟨(h a h1 r hr).1, fun d => (h a h1 r hr).2 (.inl d)⟩
    · intro b h1
      rw [← e]
      exact ⟨(h l hl b h1).1, fun d => (h l hl b h1).2 (.inr d)⟩
  · obtain ⟨x,hx,hy⟩ := exists_between e
    exact ⟨x,fun a h1 => cmp_open _ ((hmax a h1).trans_lt hx),
      fun b h1 => cmp_open _ (hy.trans_le (hmin b h1))⟩

end WaveGain
