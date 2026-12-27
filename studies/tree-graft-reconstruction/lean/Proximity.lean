import Routes
import Perturb

/-!
Upper pair budgets have a path criterion. For sufficiency, tighten every
profile by propagating all sites along shortest paths, then discard stems.
-/
noncomputable section

namespace Graft

variable {X I : Type} (T : Tree X)
variable {V E : Type}

variable (U : V → Profile X I) (B : Budget V) (r : ℝ)

def near (P : V → Bud X) : Prop :=
  (∀ u, allowed T (U u) (P u)) ∧ ∀ u v, gap T (P u) (P v) ≤ allowance B r u v

def pathTest : Prop :=
  ∀ u v b t, Route B u v b t → ∀ i j,
    T.d ((U u).site i) ((U v).site j) ≤ (U u).cap i + (U v).cap j + (b+r*t)

def metricTest : Prop :=
  ∀ u v i j, T.d ((U u).site i) ((U v).site j) ≤
    (U u).cap i + (U v).cap j + shortest B r u v

theorem travel {P : V → Bud X} (hp : near T U B r P)
    {u v : V} {b t : ℝ} (h : Route B u v b t) :
    T.d (P u).z (P v).z ≤ b+r*t := by
  induction h with
  | stay u => rw [T.self]; simp
  | direct u v =>
    have hd := hp.2 u v
    unfold gap allowance at hd
    linarith [(hp.1 u).1, (hp.1 v).1]
  | @join u v z b c w t _ _ ih ik =>
    linarith [T.triangle (P u).z (P v).z (P z).z]

theorem path_necessary {P : V → Bud X} (hp : near T U B r P) : pathTest T U B r := by
  intro u v b t hr i j
  obtain ⟨hu, hf⟩ := hp.1 u
  obtain ⟨hv, hg⟩ := hp.1 v
  unfold fits reach at hf hg
  have h := T.triangle ((U u).site i) (P u).z ((U v).site j)
  rw [T.symm ((U u).site i) (P u).z] at h
  linarith [hf i, hg j, T.triangle (P u).z (P v).z ((U v).site j), travel T U B r hp hr]

theorem use_shortest (h : pathTest T U B r) : metricTest T U B r := by
  intro u v i j
  rw [← sub_le_iff_le_add']
  apply le_csInf (costs_exist B r u v)
  rintro _ ⟨b,t,hp,rfl⟩
  rw [sub_le_iff_le_add']
  exact h u v b t hp i j

def tighten (u : V) : Profile X (V × I) where
  site p := (U p.1).site p.2
  cap p := (U p.1).cap p.2 + shortest B r u p.1

variable {r} (hr : 0 ≤ r)
include hr

theorem tightened_ok (h : metricTest T U B r) (u : V) (p q : V × I) :
    0 ≤ slack T (tighten U B r u) p q := by
  obtain ⟨v,i⟩ := p
  obtain ⟨z,j⟩ := q
  simp only [slack, tighten]
  have ht := shortest_triangle B hr v u z
  rw [shortest_symm B _ v u] at ht
  linarith [h v z i j]

theorem tightened_diff (u v : V) (p : V × I) :
    T.d ((tighten U B r u).site p) ((tighten U B r v).site p) +
      |(tighten U B r u).cap p - (tighten U B r v).cap p| ≤ shortest B r u v := by
  obtain ⟨z,i⟩ := p
  simp only [tighten, T.self, zero_add]
  have ht := shortest_triangle B hr v u z
  rw [shortest_symm B _ v u] at ht
  rw [abs_le]
  constructor <;> linarith [shortest_triangle B hr u v z]

variable [Fintype I] [Nonempty I] [Fintype V] [Nonempty V]

def place (r : ℝ) (u : V) : Bud X := ⟨(apex T (tighten U B r u)).z, 0⟩

theorem placement (h : metricTest T U B r) : near T U B r (place T U B r) := by
  have ha := fun u => (apex_nonneg T (tighten U B r u)).mpr (tightened_ok T U B hr h u)
  constructor
  · intro u
    refine ⟨le_rfl, fun i => ?_⟩
    have hh := (apex_optimal T (tighten U B r u)).1 (u,i)
    change reach T (apex T (tighten U B r u)) ((U u).site i) ≤
      (U u).cap i + shortest B r u u at hh
    rw [shortest_self _ hr, add_zero] at hh
    change T.d (apex T (tighten U B r u)).z ((U u).site i) + 0 ≤ _
    unfold reach at hh
    linarith [ha u]
  · intro u v
    have hd := lipschitz T _ _ (tightened_diff T U B hr u v)
    unfold loss at hd
    have h₀ := abs_nonneg ((apex T (tighten U B r u)).h - (apex T (tighten U B r v)).h)
    simp only [gap, place, add_zero]
    linarith [shortest_direct B hr u v]

theorem upper_iff : (∃ P, near T U B r P) ↔ pathTest T U B r :=
  ⟨fun ⟨_, h⟩ => path_necessary _ _ _ _ h,
    fun h => ⟨_, placement T U B hr (use_shortest _ _ _ _ h)⟩⟩

theorem upper_closure : (∃ P, near T U B r P) ↔ metricTest T U B r :=
  ⟨fun ⟨_, h⟩ => use_shortest _ _ _ _ (path_necessary _ _ _ _ h),
    fun h => ⟨_, placement T U B hr h⟩⟩

end Graft
