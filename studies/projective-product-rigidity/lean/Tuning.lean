import Scales

/-! # Attainment of the full product bound by strictly positive gates -/
namespace Projective
open Matrix
variable {H I J K : Type}

def tunable : {H I : Type} → Layer H I → Cascade K I → Prop
  | _, _, A, .last B => commonCut A.data B.data A.rate B.rate
  | _, _, A, @Cascade.next _ _ _ _ _ B C =>
    commonCut A.data B.data A.rate B.rate ∧ B.data.rank ≤ 2 ∧ tunable B C

theorem full_bound {C : Cascade K I} {M : Matrix I K ℝ} (h : full C M) :
    Cap M (budget C) := by
  induction C with
  | last A =>
    rw [full] at h
    rw [h]
    exact A.bound
  | next A C ih =>
    rw [full] at h
    obtain ⟨d,B,hd,hB,rfl⟩ := h
    exact cap_mul (stretch_cap hd A.bound) (ih hB)

theorem tuning_induction (C : Cascade K I) : ∀ {H : Type} [Fintype I] [Nonempty I]
    (A : Layer H I),
    (∃ M, full (.next A C) M ∧ Exact M (A.rate * budget C)) ↔ tunable A C := by
  induction C with
  | last B =>
    intro H fi ne A
    rw [tunable,← tune_iff A.inside B.inside A.bound B.bound]
    constructor
    · rintro ⟨M,hM,he⟩
      rw [full] at hM
      obtain ⟨d,N,hd,hN,rfl⟩ := hM
      rw [full] at hN
      subst N
      exact ⟨d,hd,he⟩
    · rintro ⟨d,hd,he⟩
      exact ⟨_,⟨d,B.data,hd,rfl,rfl⟩,he⟩
  | next B C ih =>
    intro H fi ne A
    rw [tunable,← tune_iff A.inside B.inside A.bound B.bound,← ih B]
    constructor
    · rintro ⟨M,hM,he⟩
      rw [full] at hM
      obtain ⟨d,N,hd,hN,rfl⟩ := hM
      rw [full] at hN
      obtain ⟨e,L,he',hL,rfl⟩ := hN
      rw [mix,mix,budget,local_triple A.inside B.inside (cascade_cap C).1
        (stretch_cap hd A.bound) (stretch_cap he' B.bound) (full_bound hL),
        pull_scale,stretch_exact he',stretch_rank _ he'] at he
      exact ⟨⟨d,hd,he.1⟩,he.2.1,_,⟨e,L,he',hL,rfl⟩,he.2.2⟩
    · rintro ⟨⟨d,hd,hD⟩,hr,N,hN,hE⟩
      rw [full] at hN
      obtain ⟨e,L,he',hL,rfl⟩ := hN
      refine ⟨_,⟨d,_,hd,⟨e,L,he',hL,rfl⟩,rfl⟩,?_⟩
      rw [mix,mix,budget,local_triple A.inside B.inside (cascade_cap C).1
        (stretch_cap hd A.bound) (stretch_cap he' B.bound) (full_bound hL),
        pull_scale,stretch_exact he',stretch_rank _ he']
      exact ⟨hD,hr,hE⟩

variable [Fintype H] [Nonempty H] [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]

theorem tuning_test (A : Layer H I) (C : Cascade K I) :
    (∃ M, full (.next A C) M ∧ tau M = A.rate * budget C) ↔ tunable A C := by
  rw [← tuning_induction C A]
  constructor
  · rintro ⟨M,h,e⟩
    exact ⟨M,h,e ▸ tau_exact (full_bound h).1⟩
  · rintro ⟨M,h,e⟩
    exact ⟨M,h,exact_unique (tau_exact e.1.1) e⟩

omit [Fintype H] [Nonempty H] in
theorem path_le_budget (C : Cascade K I) : pathValue C ≤ budget C := by
  apply (positive_supremum C).2
  rintro _ ⟨M,h,rfl⟩
  exact exact_le (tau_exact (full_bound h).1) (full_bound h)

end Projective
