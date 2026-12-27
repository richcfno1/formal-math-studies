import Decision

/-!
Classification of the extra observation at rank plus one.
-/

noncomputable section
open LinearMap Submodule Module

namespace Response
variable {A P Q : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]

variable (D : Record A P Q)

theorem subordinate (B : Submodule ℝ Q) (n : ℕ) :
    chain D ⊥ n ≤ chain D B n := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    refine sup_le_sup ih (iSup_mono fun a => ?_)
    exact map_mono (comap_mono ih)

theorem closed_range :
    expand D (range D.H) = range D.H ↔ ∀ a, range (D.G a) ≤ range D.H := by
  have h : (range D.H).comap D.H = ⊤ :=
    top_unique fun p _ => show D.H p ∈ range D.H from ⟨p, rfl⟩
  simp only [expand, h, Submodule.map_top, sup_eq_left, iSup_le_iff]

theorem step_must_grow {B : Submodule ℝ Q} {n : ℕ}
    (hg : chain D B n ≠ chain D B (n+1)) {i : ℕ} (hi : i ≤ n) :
    chain D B i ≠ chain D B (i+1) := by
  intro he
  apply hg
  induction n, hi using Nat.le_induction with
  | base => exact he
  | succ j hj ih =>
    exact congrArg (expand D) (ih (fun h => hg (congrArg (expand D) h)))

variable [FiniteDimensional ℝ Q]

theorem flag {B : Submodule ℝ Q}
    (hu : chain D B (pivot D) ≤ range D.H)
    (hg : chain D B (pivot D) ≠ chain D B (pivot D + 1)) :
    chain D B (pivot D) = range D.H ∧ B = ⊥ ∧
      ∀ i ≤ pivot D, finrank ℝ (chain D B i) = i := by
  let k := pivot D
  have strict (i : ℕ) (hi : i < k) :
      finrank ℝ (chain D B i) < finrank ℝ (chain D B (i+1)) := by
    have h := chain_mono D B (Nat.le_succ i)
    exact lt_of_le_of_ne (finrank_mono h) fun he =>
      step_must_grow D hg hi.le (eq_of_le_of_finrank_eq h he)
  have bound (i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) :
      finrank ℝ (chain D B i) + j ≤ finrank ℝ (chain D B j) + i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have h := strict j hj
      specialize ih (by omega)
      omega
  have hf (i : ℕ) (hi : i ≤ k) : finrank ℝ (chain D B i) = i := by
    have hu' : finrank ℝ (chain D B k) ≤ k := finrank_mono hu
    have h₁ := bound 0 i (Nat.zero_le _) hi
    have h₂ := bound i k hi le_rfl
    omega
  refine ⟨eq_of_le_of_finrank_eq hu (hf k le_rfl), ?_, hf⟩
  exact (eq_of_le_of_finrank_eq (bot_le : (⊥ : Submodule ℝ Q) ≤ B)
    (by rw [finrank_bot]; exact (hf 0 (Nat.zero_le _)).symm)).symm

theorem last_growth
    (h : passes D (pivot D)) (hf : ¬ passes D (pivot D + 1)) :
    chain D (ℝ ∙ D.r) (pivot D) ≠ chain D (ℝ ∙ D.r) (pivot D + 1) := by
  intro hx
  have he : chain D ⊥ (pivot D) ≠ chain D ⊥ (pivot D + 1) :=
    fun h' => hf (by unfold passes; rw [← hx, ← h']; exact h)
  have hu := ((subordinate D _ _).trans h.1)
  have hg := (flag D hu he).1
  have ht := le_antisymm h.1 (hg ▸ subordinate D (ℝ ∙ D.r) (pivot D))
  rw [chain, ht] at hx
  rw [chain, hg] at he
  exact he hx

/-- The exceptional extra step requires two zero ports, a full flag and
a shifted column outside the range of the direct block. -/
theorem last_step_iff :
    (passes D (pivot D) ∧ ¬ passes D (pivot D + 1)) ↔
      D.r = 0 ∧ D.l = 0 ∧ chain D ⊥ (pivot D) = range D.H ∧
      ¬ ∀ a, range (D.G a) ≤ range D.H := by
  constructor
  · rintro ⟨h, hf⟩
    have hx := last_growth D h hf
    obtain ⟨hu, hb, _⟩ := flag D h.1 hx
    have hl := h.2
    rw [hb] at hu
    rw [hu] at hl
    refine ⟨?_, ?_, hu, ?_⟩
    · have hr : D.r ∈ ℝ ∙ D.r := Submodule.mem_span_singleton_self _
      rw [hb, mem_bot] at hr
      exact hr
    · ext p
      exact mem_ker.mp (hl (show D.H p ∈ range D.H from ⟨p, rfl⟩))
    · intro hs
      apply hx
      rw [chain, hb, hu, (closed_range _).mpr hs]
  · rintro ⟨hr, hl, hu, hg⟩
    have hb : ℝ ∙ D.r = ⊥ := by rw [hr]; simp
    unfold passes
    rw [hb]
    constructor
    · rw [hu, hl, ker_zero]
      exact ⟨le_rfl, le_top⟩
    · intro h
      have hf := h.1
      rw [chain, hu] at hf
      exact hg ((closed_range _).mp (le_antisymm hf le_sup_left))

end Response
