import Routes
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

variable [Fintype V]

theorem spectrum_bounds (H B : Plane k V) (bs : List (Band k V))
    (hn : nested bs) (ha : agrees H B bs) {r : ℕ} (h : attainable H bs r) :
    ht H + debt B bs ≤ r ∧ r ≤ upper B (ht H) bs := by
  induction bs generalizing H B with
  | nil =>
    obtain ⟨_, hc, he⟩ := h
    cases hc
    simp [← he, debt, upper, aggregate]
  | cons b bs ih =>
    obtain ⟨x, hx, h⟩ := (attainable_cons _ _ _ _).mp h
    obtain ⟨h₁, h₂⟩ := (one_loop H B b (ha b (by simp)) _).mp ⟨x, hx, rfl⟩
    obtain ⟨hl, hu⟩ := ih _ _ (List.pairwise_cons.mp hn).2 (agrees_tail hn ha hx) h
    rw [upper, debt, ← add_assoc, ← floorStep]
    exact ⟨(Nat.add_le_add_right h₁ _).trans hl, hu.trans (upper_mono _ _ h₂)⟩

theorem spectrum_exact (H B : Plane k V) (bs : List (Band k V))
    (hn : nested bs) (ha : agrees H B bs) (r : ℕ) :
    attainable H bs r ↔ ht H + debt B bs ≤ r ∧ r ≤ upper B (ht H) bs := by
  refine ⟨spectrum_bounds H B bs hn ha, ?_⟩
  induction bs generalizing H B with
  | nil =>
    intro h
    exact ⟨[], .nil, le_antisymm h.1 h.2⟩
  | cons b bs ih =>
    have e := ha b (by simp)
    have hs := (List.pairwise_cons.mp hn).2
    obtain ⟨x, hx, he⟩ := (one_loop H B b e _).mpr ⟨le_rfl, step_interval H B b e⟩
    have hx' := agrees_tail hn ha hx
    rw [upper, debt, ← add_assoc, ← floorStep, ← he, attainable_cons]
    rintro ⟨hlo, hhi⟩
    by_cases h : r ≤ upper (adjoin B b.pole) (ht (adjoin H x)) bs
    · exact ⟨x, hx, ih _ _ hs hx' ⟨hlo, h⟩⟩
    · obtain ⟨y, hy, hy'⟩ := (one_loop H B b e _).mpr ⟨step_interval H B b e, le_rfl⟩
      refine ⟨y, hy, ih _ _ hs (agrees_tail hn ha hy) ⟨?_, by rw [hy']; exact hhi⟩⟩
      have hcap := (spectrum_bounds _ _ _ hs hx' (upper_realized _ _ _ hs hx')).1
      unfold topStep at hy'
      unfold floorStep at he
      omega

/-- Each successive prefix contributes its own ceiling plus one per remaining loop. -/
def cuts (r : ℕ) (B : Plane k V) : List (Band k V) → Prop
  | [] => True
  | b :: bs => r ≤ ceiling B b + bs.length ∧ cuts r (adjoin B b.pole) bs

omit [Fintype V] in
theorem upper_cuts (r a : ℕ) (B : Plane k V) (bs : List (Band k V)) :
    r ≤ upper B a bs ↔ r ≤ a + bs.length ∧ cuts r B bs := by
  induction bs generalizing a B with
  | nil => simp [upper, cuts]
  | cons b bs ih =>
    rw [upper, ih, cuts, topStep, List.length_cons]
    rw [← and_assoc]
    apply and_congr_left
    intro _
    omega

theorem full_criterion (H : Plane k V) (bs : List (Band k V))
    (hn : nested bs) :
    (∃ xs, compatible bs xs ∧ aggregate H xs = ⊤) ↔
      finrank k V ≤ ht H + bs.length ∧ cuts (finrank k V) H bs := by
  rw [← upper_cuts]
  have ha : agrees H H bs := fun _ _ => rfl
  constructor
  · rintro ⟨xs, h, he⟩
    exact (spectrum_bounds H H bs hn ha (r := finrank k V)
      ⟨xs, h, by rw [he, ht, finrank_top]⟩).2
  · intro h
    obtain ⟨xs, hc, he⟩ := upper_realized H H bs hn ha
    exact ⟨xs, hc, Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (h.trans_eq he.symm))⟩

end Ramification
