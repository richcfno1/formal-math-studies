import Delay

/-!
Every rank realizes the exceptional delay in a single mode. A nonzero
column reduces the optimal horizon by exactly one.
-/

noncomputable section
open LinearMap Submodule Module

namespace Response
variable (h : ℕ)

abbrev VectorAt := Fin (h+1) → ℝ

def shift : VectorAt h →ₗ[ℝ] VectorAt h where
  toFun v i := if hi : i.val < h then v ⟨i.val+1, by omega⟩ else 0
  map_add' u v := by
    ext i
    by_cases hi : i.val < h <;> simp [hi]
  map_smul' c v := by
    ext i
    by_cases hi : i.val < h <;> simp [hi]

def levels (n : ℕ) : Submodule ℝ (VectorAt h) where
  carrier := {v | ∀ i : Fin (h+1), n ≤ i.val → v i = 0}
  add_mem' hu hv i hi := by rw [Pi.add_apply, hu i hi, hv i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' a u hu i hi := by rw [Pi.smul_apply, hu i hi, smul_zero]

def dir : VectorAt h := Pi.single 0 1

theorem dir_ne : dir h ≠ 0 := fun he => by
  have := congrFun he 0
  simp [dir] at this

theorem levels_zero : levels h 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  rw [mem_bot]
  exact funext fun i => hv i (Nat.zero_le _)

theorem levels_succ (n : ℕ) : (levels h n).comap (shift h) = levels h (n+1) := by
  ext v
  change (∀ i : Fin (h+1), n ≤ i.val → shift h v i = 0) ↔
    (∀ i : Fin (h+1), n+1 ≤ i.val → v i = 0)
  constructor
  · intro hv i hi
    let j : Fin (h+1) := ⟨i.val - 1, by omega⟩
    have hj : j.val < h := by dsimp [j]; omega
    have he : (⟨j.val + 1, by omega⟩ : Fin (h+1)) = i := by
      ext
      dsimp [j]
      omega
    specialize hv j (by dsimp [j]; omega)
    change (if h' : j.val < h then v ⟨j.val+1, by omega⟩ else 0) = 0 at hv
    rw [dite_eq_left hj, he] at hv
    exact hv
  · intro hv i hi
    change (if h' : i.val < h then v ⟨i.val+1, by omega⟩ else 0) = 0
    split
    · apply hv
      exact Nat.succ_le_succ hi
    · rfl

theorem levels_one : levels h 1 = ℝ ∙ dir h := by
  apply le_antisymm
  · intro v hv
    apply mem_span_singleton.mpr
    refine ⟨v 0, ?_⟩
    ext i
    by_cases hi : i = 0
    · subst i
      simp [dir]
    · have hz := hv i (Nat.one_le_iff_ne_zero.mpr fun he => hi (Fin.ext he))
      simp [dir, hz, hi]
  · apply (span_singleton_le_iff_mem _ _).mpr
    intro i hi
    have hne : i ≠ 0 := by intro he; subst i; simp at hi
    simp [dir, hne]

theorem shift_range : range (shift h) = levels h h := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩ i hi
    simp [shift, not_lt.mpr hi]
  · intro hv
    let u : VectorAt h := fun i => v ⟨i.val - 1, by omega⟩
    refine ⟨u, ?_⟩
    ext i
    by_cases hi : i.val < h
    · simp [shift, hi, u]
    · simp [shift, hi, hv i (by omega)]

def delayed (r : VectorAt h) : Record Unit (VectorAt h) (VectorAt h) :=
  ⟨shift h, fun _ => LinearMap.id, r, 0⟩

theorem delayed_rank (r : VectorAt h) : pivot (delayed h r) = h := by
  have hz : ker (shift h) = ℝ ∙ dir h := by
    have ha := levels_succ h 0
    rw [levels_zero, levels_one] at ha
    exact ha
  have hc := finrank_range_add_finrank_ker (shift h)
  rw [hz, finrank_span_singleton (dir_ne h), finrank_pi, Fintype.card_fin] at hc
  exact Nat.add_right_cancel hc

theorem delayed_chain (r : VectorAt h) (i n : ℕ) :
    chain (delayed h r) (levels h i) n = levels h (i+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain, ih, expand]
    change levels h (i+n) ⊔
      (⨆ _ : Unit, ((levels h (i+n)).comap (shift h)).map LinearMap.id) = _
    rw [Submodule.map_id, iSup_const, levels_succ, sup_eq_right.mpr]
    · rfl
    exact fun _ hv j hj => hv j (Nat.le_trans (Nat.le_succ _) hj)

theorem delayed_test (r : VectorAt h) {i : ℕ} (hi : ℝ ∙ r = levels h i) (n : ℕ) :
    passes (delayed h r) n ↔ i+n ≤ h := by
  unfold passes
  change (chain (delayed h r) (ℝ ∙ r) n ≤ range (shift h) ∧ _ ≤ ker
    (0 : VectorAt h →ₗ[ℝ] ℝ)) ↔ _
  rw [ker_zero, and_iff_left le_top, hi, delayed_chain, shift_range]
  constructor
  · intro hsub
    by_contra! hh
    have hm : (fun _ => (1 : ℝ)) ∈ levels h (i+n) :=
      fun j hj => by omega
    have hz := hsub hm (Fin.last h) le_rfl
    exact one_ne_zero hz
  · intro hn v hv j hj
    exact hv j (hn.trans hj)

theorem delay_example (n : ℕ) :
    pivot (delayed h 0) = h ∧ (passes (delayed h 0) n ↔ n ≤ h) ∧
    (dir h ≠ 0 ∧ pivot (delayed h (dir h)) = h ∧ (passes (delayed h (dir h)) n ↔ n < h)) := by
  refine ⟨delayed_rank _ _, ?_, dir_ne _, delayed_rank _ _, ?_⟩
  · rw [delayed_test h 0 (i:=0) (by rw [levels_zero]; simp), zero_add]
  · rw [delayed_test h (dir h) (levels_one h).symm]
    omega

end Response
