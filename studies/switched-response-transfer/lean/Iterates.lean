import Ports

/-!
Two increasing subspace sequences. The first follows initial states
consistent with the column. The second follows uncertainty alone.
-/
noncomputable section
open LinearMap Submodule Module

namespace Response
variable {A P Q X : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup X] [Module ℝ X]

variable (M : Model A P Q X) (B : Submodule ℝ X)

def grow (Z : Submodule ℝ X) : Submodule ℝ X :=
  Z ⊔ ⨆ a, Z.map (M.T a)

def tower : ℕ → Submodule ℝ X
  | 0 => B
  | n+1 => grow M (tower n)

def possible := tower M (ker M.K ⊔ ℝ ∙ M.x)

def errorSpace := tower M (ker M.K)

def certified (n : ℕ) : Prop :=
  possible M n ≤ range M.J ∧ errorSpace M n ≤ ker M.y

theorem tower_mono : Monotone (tower M B) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

theorem grow_step (a : A) (n : ℕ) {x : X} (hx : x ∈ tower M B n) :
    M.T a x ∈ tower M B (n+1) := by
  exact (le_sup_of_le_right (le_iSup (fun a => (tower M B n).map (M.T a)) a) :
    (tower M B n).map (M.T a) ≤ grow M (tower M B n)) ⟨x, hx, rfl⟩

theorem tower_run {n : ℕ} {w : List A} (hw : w.length ≤ n) {x : X} (hx : x ∈ B) :
    run M w x ∈ tower M B n := by
  refine tower_mono M B hw ?_
  clear hw
  induction w with
  | nil => exact hx
  | cons a w ih => exact grow_step M B a _ ih

theorem tower_le (n : ℕ) (U : Submodule ℝ X) :
    tower M B n ≤ U ↔
      ∀ w : List A, w.length ≤ n → ∀ x ∈ B, run M w x ∈ U := by
  constructor
  · intro h w hw x hx
    exact h (tower_run M B hw hx)
  · induction n generalizing U with
    | zero =>
      intro h x hx
      exact h [] (by simp) x hx
    | succ n ih =>
      intro h
      refine sup_le ((ih U) fun w hw => h w (by omega)) (iSup_le fun a => ?_)
      refine map_le_iff_le_comap.mpr (ih _ ?_)
      intro w hw x hx
      exact h (a :: w) (by simpa) x hx

theorem included (n : ℕ) : errorSpace M n ≤ possible M n := by
  refine (tower_le _ _ _ _).mpr ?_
  intro w hw x hx
  exact tower_run M _ hw (show x ∈ ker M.K ⊔ ℝ ∙ M.x from (show ker M.K ≤ ker M.K ⊔ ℝ ∙ M.x from le_sup_left) hx)

theorem possible_le (n : ℕ) (U : Submodule ℝ X) :
    possible M n ≤ U ↔ ∀ w : List A, w.length ≤ n →
      ∀ v ∈ ker M.K, run M w (M.x + v) ∈ U := by
  constructor
  · intro h w hw v hv
    exact h (tower_run M _ hw (Submodule.add_mem _
      ((span_singleton_le_iff_mem _ _).mp le_sup_right) ((show ker M.K ≤ ker M.K ⊔ ℝ ∙ M.x from le_sup_left) hv)))
  · intro h
    apply (tower_le _ _ _ _).mpr
    intro w hw
    have hx := h w hw 0 (zero_mem _)
    rw [add_zero] at hx
    suffices (ker M.K ⊔ ℝ ∙ M.x) ≤ U.comap (run M w) from fun _ hr => this hr
    refine sup_le ?_ ((span_singleton_le_iff_mem _ _).mpr hx)
    intro v hv
    have hv' := h w hw v hv
    rw [map_add] at hv'
    exact (Submodule.add_mem_iff_right _ hx).mp hv'

theorem tower_fixed {j : ℕ} (he : tower M B j = tower M B (j + 1)) {k : ℕ}
    (hk : j ≤ k) : tower M B k = tower M B j := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [tower, ih, ← show tower M B j = grow M (tower M B j) from he]

variable [FiniteDimensional ℝ X]

theorem stabilizes {k : ℕ} (hg : finrank ℝ (tower M B (k+1)) ≤ finrank ℝ B + k) :
    ∀ n, tower M B n ≤ tower M B (k+1) := by
  have hf : ∃ j ≤ k, tower M B j = tower M B (j + 1) := by
    by_contra! h
    have aux (i : ℕ) (hi : i ≤ k+1) :
        finrank ℝ B + i ≤ finrank ℝ (tower M B i) := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        have le := tower_mono M B (Nat.le_succ i)
        have lt : finrank ℝ (tower M B i) < finrank ℝ (tower M B (i+1)) :=
          lt_of_le_of_ne (finrank_mono le) fun he => h i (by omega)
            (eq_of_le_of_finrank_eq le he)
        specialize ih (by omega)
        omega
    specialize aux (k+1) le_rfl
    omega
  obtain ⟨j, hj, he⟩ := hf
  intro n
  rcases le_total n (k+1) with h | h
  · exact tower_mono _ _ h
  · rw [tower_fixed _ _ he (show j ≤ n by omega)]
    exact tower_mono _ _ (by omega)

theorem finite_test (hc : covered M) (h : certified M (pivot (observe M) + 1)) :
    ∀ n, certified M n := by
  have hu := covered_dimension M hc
  have hs := finrank_mono h.1
  have he := finrank_mono ((included M _).trans h.1)
  have h₀ := finrank_mono (show ker M.K ≤ ker M.K ⊔ ℝ ∙ M.x from le_sup_left)
  unfold possible at hs
  unfold errorSpace at he
  intro n
  exact ⟨(stabilizes M _ (by omega) n).trans h.1, (stabilizes M _ (by omega) n).trans h.2⟩

end Response
