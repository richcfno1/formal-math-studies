import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A geodesic metric space satisfying the tree four-point inequality.
Stems are allowed to be signed until a physical graft is requested.
-/

noncomputable section
namespace Graft

structure Tree (X : Type) where
  d : X → X → ℝ
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  nonneg : ∀ x y, 0 ≤ d x y
  sep : ∀ {x y}, d x y = 0 → x = y
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  four : ∀ a b c z, d a b + d c z ≤ max (d a c + d b z) (d a z + d b c)
  segment : ∀ a b t, 0 ≤ t → t ≤ d a b →
    ∃ z, d z a = t ∧ d z b = d a b - t

structure Bud (X : Type) where
  z : X
  h : ℝ

structure Profile (X I : Type) where
  site : I → X
  cap : I → ℝ

variable {X I : Type} (T : Tree X)

def reach (p : Bud X) (a : X) := T.d p.z a + p.h

def gap (p q : Bud X) := T.d p.z q.z + p.h + q.h

def fits (U : Profile X I) (p : Bud X) : Prop :=
  ∀ i, reach T p (U.site i) ≤ U.cap i

def allowed (U : Profile X I) (p : Bud X) : Prop := 0 ≤ p.h ∧ fits T U p

def dominates (p q : Bud X) : Prop := T.d p.z q.z + q.h ≤ p.h

theorem on_path {a b z : X} (h : T.d z a + T.d z b = T.d a b) (q : X) :
    T.d z q = max (T.d q a - T.d z a) (T.d q b - T.d z b) := by
  apply le_antisymm
  · have hf := T.four z q a b
    rcases le_max_iff.mp hf with h₁ | h₂
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (by linarith)
  · have ha := T.triangle q z a
    have hb := T.triangle q z b
    rw [T.symm q z] at ha hb
    exact max_le (by linarith) (by linarith)

theorem reach_mono {p q : Bud X} (h : dominates T p q) (a : X) :
    reach T q a ≤ reach T p a := by
  unfold reach
  unfold dominates at h
  linarith [T.triangle q.z p.z a, T.symm q.z p.z]

theorem gap_symm (p q : Bud X) : gap T p q = gap T q p := by
  unfold gap
  rw [T.symm]
  ring

theorem gap_mono {p q u v : Bud X} (hp : dominates T p u) (hq : dominates T q v) :
    gap T u v ≤ gap T p q := by
  unfold gap
  unfold dominates at *
  linarith [T.triangle u.z p.z v.z, T.triangle p.z q.z v.z, T.symm u.z p.z]

theorem dominates_antisymm {p q : Bud X} (hp : dominates T p q) (hq : dominates T q p) :
    p = q := by
  unfold dominates at *
  have hz := T.sep (show T.d p.z q.z = 0 by
    linarith [T.nonneg p.z q.z, T.nonneg q.z p.z])
  have hh : p.h = q.h := by linarith [T.nonneg p.z q.z, T.nonneg q.z p.z]
  cases p
  cases q
  simp_all

end Graft

end

/-! Every finite cap profile has a unique greatest signed graft. -/
noncomputable section

namespace Graft

variable {X I : Type} (T : Tree X)

variable (U : Profile X I)

def slack (i j : I) := U.cap i + U.cap j - T.d (U.site i) (U.site j)

def active (p : Bud X) (i j : I) : Prop :=
  reach T p (U.site i) = U.cap i ∧ reach T p (U.site j) = U.cap j ∧
  T.d p.z (U.site i) + T.d p.z (U.site j) = T.d (U.site i) (U.site j)

def optimal (p : Bud X) : Prop := fits T U p ∧ ∃ i j, active T U p i j

theorem slack_bound {p : Bud X} (hp : fits T U p) (i j : I) : 2*p.h ≤ slack T U i j := by
  have h := T.triangle (U.site i) p.z (U.site j)
  rw [T.symm (U.site i) p.z] at h
  unfold slack
  unfold fits reach at hp
  linarith [hp i, hp j]

theorem contact {p : Bud X} {i j : I} (hp : fits T U p)
    (hh : 2*p.h = slack T U i j) : active T U p i j := by
  have h := T.triangle (U.site i) p.z (U.site j)
  rw [T.symm (U.site i) p.z] at h
  unfold active reach
  unfold slack at hh
  unfold fits reach at hp
  exact ⟨by linarith [hp i, hp j], by linarith [hp i, hp j], by linarith [hp i, hp j]⟩

theorem height_at_contact {p : Bud X} {i j : I} (h : active T U p i j) :
    2*p.h = slack T U i j := by
  obtain ⟨hi, hj, ht⟩ := h
  unfold reach at hi hj
  unfold slack
  linarith

theorem cone {p : Bud X} (hp : optimal T U p) (q : Bud X) :
    fits T U q ↔ dominates T p q := by
  obtain ⟨hf, i, j, hi, hj, ht⟩ := hp
  constructor
  · intro hq
    unfold dominates
    rw [on_path T ht]
    unfold reach at hi hj
    unfold fits reach at hq
    rcases max_choice (T.d q.z (U.site i) - T.d p.z (U.site i))
      (T.d q.z (U.site j) - T.d p.z (U.site j)) with he | he <;>
      rw [he] <;> linarith [hq i, hq j]
  · exact fun h i => (reach_mono T h _).trans (hf i)

theorem unique {p q : Bud X} (hp : optimal T U p) (hq : optimal T U q) : p = q :=
  dominates_antisymm T ((cone T U hp q).mp hq.1) ((cone T U hq p).mp hp.1)

theorem realize_pair (i j : I) (hm : ∀ u v, slack T U i j ≤ slack T U u v) :
    ∃ p, fits T U p ∧ active T U p i j := by
  let h := slack T U i j / 2
  have hi := hm i i
  have hj := hm j j
  unfold slack at hi hj
  rw [T.self] at hi hj
  have he : 2*h = U.cap i + U.cap j - T.d (U.site i) (U.site j) := by
    unfold h slack
    ring
  obtain ⟨z, hzi, hzj⟩ := T.segment (U.site i) (U.site j) (U.cap i - h)
    (by linarith) (by linarith)
  have hz : T.d z (U.site i) + T.d z (U.site j) = T.d (U.site i) (U.site j) := by linarith
  refine ⟨⟨z, h⟩, ?_, ?_⟩
  · intro k
    change T.d z (U.site k) + h ≤ U.cap k
    rw [on_path T hz]
    have h₁ := hm k i
    have h₂ := hm k j
    unfold slack at h₁ h₂
    rcases max_choice (T.d (U.site k) (U.site i) - T.d z (U.site i))
      (T.d (U.site k) (U.site j) - T.d z (U.site j)) with h' | h' <;>
      rw [h'] <;> linarith
  · exact ⟨by change T.d z (U.site i) + h = _; linarith,
      by change T.d z (U.site j) + h = _; linarith, hz⟩

variable [Fintype I] [Nonempty I]

theorem exists_optimal : ∃ p, optimal T U p := by
  obtain ⟨⟨i,j⟩, _, hm⟩ := Finset.exists_min_image Finset.univ
    (fun a : I × I => slack T U a.1 a.2) Finset.univ_nonempty
  obtain ⟨p, hp, ha⟩ := realize_pair T U i j (fun u v => hm (u,v) (Finset.mem_univ _))
  exact ⟨p, hp, i, j, ha⟩

def apex : Bud X := Classical.choose (exists_optimal T U)

theorem apex_optimal : optimal T U (apex T U) := Classical.choose_spec (exists_optimal T U)

theorem cone_iff (q : Bud X) :
    fits T U q ↔ T.d (apex T U).z q.z + q.h ≤ (apex T U).h :=
  cone T U (apex_optimal T U) q

theorem apex_nonneg : 0 ≤ (apex T U).h ↔ ∀ i j, 0 ≤ slack T U i j := by
  obtain ⟨hf, i, j, ha⟩ := apex_optimal T U
  exact ⟨fun h k l => by linarith [slack_bound T U hf k l],
    fun h => by linarith [height_at_contact T U ha, h i j]⟩

theorem one_feasible : (∃ q, allowed T U q) ↔ ∀ i j, 0 ≤ slack T U i j := by
  constructor
  · rintro ⟨q, h, hf⟩ i j
    linarith [slack_bound T U hf i j]
  · exact fun h => ⟨_, (apex_nonneg T U).mpr h, (apex_optimal T U).1⟩

end Graft
