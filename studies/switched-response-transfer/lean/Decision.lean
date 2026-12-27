import Transport

/-!
Eliminate the hidden state from both tests. All operations on the record
are sums, images, inverse images and inclusions of linear subspaces.
-/
noncomputable section
open LinearMap Submodule Module

namespace Response
variable {A P Q X : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup X] [Module ℝ X]

variable (D : Record A P Q)

def expand (W : Submodule ℝ Q) : Submodule ℝ Q :=
  W ⊔ ⨆ a, (W.comap D.H).map (D.G a)

def chain (B : Submodule ℝ Q) : ℕ → Submodule ℝ Q
  | 0 => B
  | n+1 => expand D (chain B n)

def passes (n : ℕ) : Prop :=
  chain D (ℝ ∙ D.r) n ≤ range D.H ∧ (chain D ⊥ n).comap D.H ≤ ker D.l

theorem chain_mono (B : Submodule ℝ Q) : Monotone (chain D B) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

variable (M : Model A P Q X)

theorem pull_back {U : Submodule ℝ X} (hu : ker M.K ≤ U) :
    ((U.map M.K).comap (observe M).H) = U.comap M.J := by
  change comap (M.K ∘ₗ M.J) _ = _
  rw [Submodule.comap_comp, comap_map_eq_self hu]

theorem maps_grow {U : Submodule ℝ X} (hu : ker M.K ≤ U) (hs : U ≤ range M.J) :
    (grow M U).map M.K = expand (observe M) (U.map M.K) := by
  rw [grow, expand, Submodule.map_sup, Submodule.map_iSup, pull_back M hu]
  congr 1
  apply iSup_congr
  intro a
  change _ = map (M.K ∘ₗ (M.T a ∘ₗ M.J)) _
  rw [Submodule.map_comp, Submodule.map_comp, map_comap_eq_self hs]

theorem test_image (hc : covered M) (U : Submodule ℝ X) :
    U.map M.K ≤ range (observe M).H ↔ U ≤ range M.J := by
  change _ ≤ range (M.K ∘ₗ M.J) ↔ _
  rw [range_comp, map_le_iff_le_comap, comap_map_eq_self hc]

theorem data_lift (hc : covered M) {B : Submodule ℝ X} (hb : ker M.K ≤ B)
    (n : ℕ) (h : tower M B n ≤ range M.J ∨
      chain (observe M) (B.map M.K) n ≤ range (observe M).H) :
    chain (observe M) (B.map M.K) n = (tower M B n).map M.K := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h' : tower M B n ≤ range M.J ∨
        chain (observe M) (B.map M.K) n ≤ range (observe M).H := by
      exact h.imp (fun ha => (tower_mono _ _ (Nat.le_succ _)).trans ha)
        (fun ha => (chain_mono _ _ (Nat.le_succ _)).trans ha)
    specialize ih h'
    rw [ih, test_image _ hc] at h'
    rw [chain, tower, ih, maps_grow M (hb.trans (tower_mono M B (Nat.zero_le _)))
      (h'.elim id id)]

theorem decision (hc : covered M) (n : ℕ) :
    passes (observe M) n ↔ certified M n := by
  have hz : (ker M.K).map M.K = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    exact show M.K v = 0 from mem_ker.mp hv
  have hx : (ker M.K ⊔ ℝ ∙ M.x).map M.K = ℝ ∙ (observe M).r := by
    rw [Submodule.map_sup, hz, bot_sup_eq, Submodule.map_span, Set.image_singleton]
    rfl
  unfold passes certified
  rw [← hx, ← hz]
  have hs : (chain (observe M) ((ker M.K ⊔ ℝ ∙ M.x).map M.K) n ≤
      range (observe M).H) ↔ possible M n ≤ range M.J := by
    constructor
    · intro h
      rw [data_lift _ hc le_sup_left n (Or.inr h), test_image _ hc] at h
      exact h
    · intro h
      rw [data_lift _ hc le_sup_left n (Or.inl h), test_image _ hc]
      exact h
  rw [hs]
  apply and_congr_right
  intro h
  have he := (included M n).trans h
  unfold errorSpace at he ⊢
  rw [data_lift _ hc le_rfl n (Or.inl he), pull_back _ (tower_mono M (ker M.K)
    (Nat.zero_le _))]
  change _ ≤ ker (M.y ∘ₗ M.J) ↔ _
  rw [ker_comp, ← map_le_iff_le_comap, map_comap_eq_self he]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ P]

theorem identified_iff (ht : tight M) (n : ℕ) :
    identified M n ↔ passes (observe M) n := by
  rw [decision _ (tight_covered _ ht)]
  constructor
  · intro h
    by_contra hn
    obtain ⟨w, hw, ha⟩ := obstruction M hn
    obtain ⟨L, hd, _, _, _, he⟩ := ha (answer M w + 1)
    have hl : tight L := by unfold tight; rw [← hd]; exact ht
    have h' := h X L hd hl w hw
    linarith
  · intro h Z _ _ _ L hd hl w hw
    exact determined M L (tight_covered _ hl) hd h w hw

theorem first_failure (ht : tight M) {n : ℕ} (hn : ¬ passes (observe M) n)
    (he : ∀ i < n, passes (observe M) i) :
    ∃ w : List A, w.length = n ∧ freeWord M w := by
  obtain ⟨w, hw, ha⟩ := obstruction M (fun h => hn ((decision M (tight_covered _ ht) n).mpr h))
  refine ⟨w, hw.eq_or_lt.resolve_right ?_, ha⟩
  intro h
  obtain ⟨L, hd, _, _, _, hb⟩ := ha (answer M w + 1)
  have hl : tight L := by unfold tight; rw [← hd]; exact ht
  have hh := (identified_iff M ht w.length).mpr (he _ h) X L hd hl w le_rfl
  linarith

theorem global_decision (ht : tight M) :
    (∀ n, identified M n) ↔ passes (observe M) (pivot (observe M) + 1) := by
  have hc := tight_covered _ ht
  refine ⟨fun h => (identified_iff _ ht _).mp (h _), fun h n => ?_⟩
  rw [identified_iff _ ht, decision _ hc]
  exact finite_test M hc ((decision M hc _).mp h) n

end Response
