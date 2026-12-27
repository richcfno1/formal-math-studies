import Dilations

noncomputable section
namespace Fusion
variable {ι : Type*}

inductive Vary : List (Graph ι) → List (Graph ι) → Prop
  | empty : Vary [] []
  | next {L U : List (Graph ι)} (G : Graph ι) (a : Scale) (h : Vary L U) :
      Vary (G::L) (scale a G::U)

theorem erase (L : List (Graph ι)) :
    ∃ U, Vary L U ∧ aggregate U = 0 := by
  induction L with
  | nil => exact ⟨[],.empty,rfl⟩
  | cons A L ih =>
    obtain ⟨U,h,hu⟩ := ih
    exact ⟨_,.next A 0 h,by rw [aggregate,scale_zero,hu,plus_zero]⟩

theorem isolate {G : Graph ι} {L : List (Graph ι)} (h : G ∈ L) :
    ∃ U, Vary L U ∧ aggregate U = G := by
  induction L with
  | nil => simp at h
  | cons A L ih =>
    rcases List.mem_cons.mp h with h|h
    · obtain ⟨U,v,e⟩ := erase L
      exact ⟨_,.next A 1 v,by rw [aggregate,scale_one,e,plus_zero,h]⟩
    obtain ⟨U,v,e⟩ := ih h
    exact ⟨_,.next A 0 v,by rw [aggregate,scale_zero,e,zero_plus]⟩

variable [Fintype ι] (M : Mass ι)

theorem trivial_safe (G : Graph ι) : safe M G 0 := by
  have e := scale_zero G
  intro i j _
  rw [← e,scale_margin]
  exact le_of_eq (zero_mul _).symm

theorem uniform_safe (G : Graph ι) (a : Scale) {L U : List (Graph ι)} (v : Vary L U)
    (h : ∀ H ∈ L, safe M G H) : safe M (scale a G) (aggregate U) := by
  induction v with
  | empty => exact trivial_safe M _
  | @next L U H b _ ih =>
    intro i j e
    have ht := ((scaled_edge G a i j).mp e).2
    have h₁ : 0 ≤ margin M (scale b H) i j := by
      rw [scale_margin]
      exact mul_nonneg b.pos (h H (by simp) i j ht)
    exact le_trans (add_nonneg h₁ (ih (fun B hb => h B (List.mem_cons_of_mem H hb)) i j e))
      (margin_add _ _ M i j)

def robust (L : List (Graph ι)) := ∀ U, Vary L U → exactRun M U

theorem uniform (L : List (Graph ι)) :
    robust M L ↔ L.Pairwise (safe M) := by
  induction L with
  | nil =>
    refine ⟨fun _ => .nil,?_⟩
    intro _ U v
    cases v
    exact base M
  | cons G L ih =>
    rw [List.pairwise_cons,← ih]
    constructor
    · intro h
      constructor
      · intro H hH
        obtain ⟨U,v,hU⟩ := isolate hH
        have hh := ((split M _ U).mp (h _ (.next G 1 v))).1
        rwa [scale_one,hU] at hh
      intro U v
      exact suffix M _ U (h _ (.next G 0 v))
    rintro ⟨h,hL⟩ U v
    cases v with
    | next _ a hv => exact (split M _ _).mpr ⟨uniform_safe M G a hv h,hL _ hv⟩

end Fusion
