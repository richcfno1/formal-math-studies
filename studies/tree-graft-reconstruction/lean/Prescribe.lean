import Proximity

/-!
Exact projections of the upper-budget solution set onto any subset of
backbone locations. The other coordinates are filled in by the same algorithm.
-/

noncomputable section

namespace Graft

variable {X I : Type} (T : Tree X)
variable {V E : Type}

open scoped Classical

variable (U : V → Profile X I) (B : Budget V) (r : ℝ)

def atSite (x : X) : Bud X := ⟨x,0⟩

def positioned (f : V → X) : Prop := near T U B r (fun u => atSite (f u))

variable (fixed : V → Prop) (a : V → X)

def prescribed : V → Profile X (Bool × I)
  | u =>
    ⟨fun p => if p.1 = true ∧ fixed u then a u else (U u).site p.2,
      fun p => if p.1 = true ∧ fixed u then 0 else (U u).cap p.2⟩

def consistent : Prop :=
  metricTest T U B r ∧
  (∀ u, fixed u → fits T (tighten U B r u) (atSite (a u))) ∧
  (∀ u v, fixed u → fixed v → T.d (a u) (a v) ≤ shortest B r u v)

theorem positioned_shortest {f : V → X} (h : positioned T U B r f) (u v : V) :
    T.d (f u) (f v) ≤ shortest B r u v := by
  refine le_csInf (costs_exist B r u v) ?_
  rintro _ ⟨b,t,hp,rfl⟩
  exact travel T U B r h hp

theorem restriction {f : V → X} (h : positioned T U B r f)
    (ha : ∀ u, fixed u → f u = a u) : consistent T U B r fixed a := by
  refine ⟨use_shortest _ _ _ _ (path_necessary _ _ _ _ h), ?_, ?_⟩
  · rintro u hu ⟨v,i⟩
    have hh := (h.1 v).2 i
    simp only [atSite, reach, add_zero] at hh
    simp only [tighten, atSite, reach, add_zero, ← ha u hu]
    linarith [positioned_shortest T U B r h u v, T.triangle (f u) (f v) ((U v).site i)]
  · intro u v hu hv
    rw [← ha u hu, ← ha v hv]
    exact positioned_shortest T U B r h u v

theorem prescribed_test (h : consistent T U B r fixed a) :
    metricTest T (prescribed U fixed a) B r := by
  rintro u v ⟨i,k⟩ ⟨j,l⟩
  simp only [prescribed]
  split_ifs with hu hv hv
  · simpa only [zero_add] using h.2.2 u v hu.2 hv.2
  · have hx := h.2.1 u hu.2 (v,l)
    simpa [tighten,reach,atSite] using hx
  · have hx := h.2.1 v hv.2 (u,k)
    rw [T.symm, shortest_symm B r u v]
    simpa [tighten,reach,atSite] using hx
  · exact h.1 u v k l

variable [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]

theorem extend_positions (hr : 0 ≤ r) :
    (∃ f, positioned T U B r f ∧ ∀ u, fixed u → f u = a u) ↔
      consistent T U B r fixed a := by
  refine ⟨fun ⟨f,h,ha⟩ => restriction T U B r fixed a h ha, fun h => ?_⟩
  let F := prescribed U fixed a
  let f := fun u => (apex T (tighten F B r u)).z
  have hp := placement T F B hr (prescribed_test T U B r fixed a h)
  refine ⟨f, ⟨fun u => ⟨le_rfl, ?_⟩, hp.2⟩, ?_⟩
  · intro i
    have hm := (hp.1 u).2 (false,i)
    change reach T (atSite (f u)) ((prescribed U fixed a u).site (false,i)) ≤
      (prescribed U fixed a u).cap (false,i) at hm
    simpa [prescribed] using hm
  · intro u hu
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    have hm := (hp.1 u).2 (true,i)
    change reach T (atSite (f u)) ((prescribed U fixed a u).site (true,i)) ≤
      (prescribed U fixed a u).cap (true,i) at hm
    simp [prescribed,hu,reach,atSite] at hm
    exact T.sep (le_antisymm hm (T.nonneg _ _))

theorem marginal (hr : 0 ≤ r) (hf : metricTest T U B r) (u : V) (x : X) :
    (∃ f, positioned T U B r f ∧ f u = x) ↔
      T.d (apex T (tighten U B r u)).z x ≤ (apex T (tighten U B r u)).h := by
  have h := extend_positions T U B r (fun v => v = u) (fun _ => x) hr
  constructor
  · rintro ⟨f,hp,hx⟩
    have hm := (h.mp ⟨f,hp, by simpa⟩).2.1 u rfl
    simpa [atSite] using (cone_iff _ _ _).mp hm
  · intro hx
    have ht : consistent T U B r (fun v => v = u) (fun _ => x) := by
      refine ⟨hf, ?_, ?_⟩
      · rintro _ rfl
        exact (cone_iff _ _ _).mpr (by simpa [atSite])
      · intro _ _ _ _
        rw [T.self]
        exact shortest_nonneg B hr _ _
    obtain ⟨f,hp,he⟩ := h.mpr ht
    exact ⟨f,hp,he u rfl⟩

end Graft
