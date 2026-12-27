import Iterates
import Assemble

/-!
Transport through common probes. A change of hidden coordinates need
not exist. Different prefixes may use different lifts in the port space.
-/
noncomputable section
open LinearMap Submodule Module

namespace Response
variable {A P Q X : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup X] [Module ℝ X]

variable (M : Model A P Q X) {Y : Type} [AddCommGroup Y] [Module ℝ Y]
  (N : Model A P Q Y)

theorem align (hc : covered N) (hd : observe M = observe N)
    {u : X} {v : Y} (hu : u ∈ range M.J) (hv : M.K u = N.K v) :
    ∃ p : P, N.J p = v ∧ M.J p - u ∈ ker M.K := by
  obtain ⟨q, rfl⟩ := hu
  have h (t : P) : M.K (M.J t) = N.K (N.J t) :=
    congrArg (fun D => D.H t) hd
  have hk : v - N.J q ∈ ker N.K := by
    rw [mem_ker, map_sub, ← h q, hv, sub_self]
  obtain ⟨r, hr⟩ := hc hk
  refine ⟨q+r, by rw [map_add, hr, add_sub_cancel], ?_⟩
  rw [mem_ker, map_sub, h, map_add N.J, hr, add_sub_cancel, hv, sub_self]

theorem transport (hc : covered N) (hd : observe M = observe N)
    {n : ℕ} (hs : possible M n ≤ range M.J) (w : List A) (hw : w.length ≤ n) :
    ∃ p : P, N.J p = run N w N.x ∧ M.J p ∈ possible M w.length ∧
      M.J p - run M w M.x ∈ errorSpace M w.length := by
  have sub (i : ℕ) (hi : i ≤ n) : possible M i ≤ range M.J :=
    (tower_mono M _ hi).trans hs
  induction w with
  | nil =>
    have hx : M.x ∈ possible M 0 := (span_singleton_le_iff_mem _ _).mp le_sup_right
    obtain ⟨p, hp, he⟩ := align M N hc hd (sub 0 hw hx)
      (show M.K M.x = N.K N.x from congrArg Record.r hd)
    refine ⟨p, hp, ?_, he⟩
    have hm := included M 0 he
    rw [← sub_add_cancel (M.J p) M.x]
    exact Submodule.add_mem _ hm hx
  | cons a w ih =>
    rw [List.length_cons] at hw
    obtain ⟨p, hp, hs', he⟩ := ih (by omega)
    have step := grow_step M _ a w.length hs'
    have ht : M.K (M.T a (M.J p)) = N.K (N.T a (N.J p)) :=
      congrArg (fun D => D.G a p) hd
    obtain ⟨q, hq, hv⟩ := align M N hc hd (sub _ hw step) ht
    have hv' : M.J q - M.T a (M.J p) ∈ errorSpace M (w.length+1) :=
      tower_mono M (ker M.K) (Nat.zero_le _) hv
    refine ⟨q, by rw [hq, hp]; rfl, ?_, ?_⟩
    · rw [← sub_add_cancel (M.J q) (M.T a (M.J p))]
      exact Submodule.add_mem _ (included M _ hv') step
    · have e := grow_step M _ a w.length he
      rw [map_sub] at e
      have h := Submodule.add_mem _ hv' e
      rw [sub_add_sub_cancel] at h
      exact h

theorem determined (hc : covered N) (hd : observe M = observe N)
    {n : ℕ} (hs : certified M n) (w : List A) (hw : w.length ≤ n) :
    answer M w = answer N w := by
  obtain ⟨p, hp, _, he⟩ := transport M N hc hd hs.1 w hw
  have hy : M.y (M.J p) = N.y (N.J p) := congrArg (fun D => D.l p) hd
  have h := hs.2 (tower_mono M (ker M.K) hw he)
  rw [mem_ker, map_sub, sub_eq_zero] at h
  exact h.symm.trans (by rw [hy, hp]; rfl)

/-- Quantification over all least-dimensional realizations of the same record. -/
def identified (n : ℕ) : Prop :=
  ∀ (Z : Type) [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (L : Model A P Q Z), observe M = observe L → tight L →
      ∀ w : List A, w.length ≤ n → answer M w = answer L w

/-- A given word already realizes every real value at fixed state dimension. -/
def freeWord (w : List A) : Prop :=
  ∀ b : ℝ, ∃ R : Model A P Q X, observe M = observe R ∧ R.J = M.J ∧ R.K = M.K ∧
    R.T = M.T ∧ answer R w = b

def adjust (z : X) (f : X →ₗ[ℝ] ℝ) : Model A P Q X := { M with x := z, y := f }

theorem run_adjust (z : X) (f : X →ₗ[ℝ] ℝ) (w : List A) :
    run (adjust M z f) w = run M w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [run, ih]; rfl

theorem free_output (w : List A) {v : X} (hv : v ∈ ker M.K)
    (ho : run M w (M.x + v) ∉ range M.J) : freeWord M w := by
  have hn : (range M.J).mkQ (run M w (M.x + v)) ≠ 0 :=
    fun h => ho ((Submodule.Quotient.mk_eq_zero _).mp h)
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  let f := g ∘ₗ (range M.J).mkQ
  intro b
  let c := b - M.y (run M w (M.x + v))
  refine ⟨adjust M (M.x + v) (M.y + c • f), ?_, rfl, rfl, rfl, ?_⟩
  · have hr : M.K (M.x + v) = M.K M.x := by rw [map_add, mem_ker.mp hv, add_zero]
    have hl : (M.y + c • f) ∘ₗ M.J = M.y ∘ₗ M.J := by
      ext p
      have hq : (range M.J).mkQ (M.J p) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨p, rfl⟩
      simp [f, hq]
    unfold observe adjust
    dsimp
    rw [hl, hr]
  · rw [answer, run_adjust]
    change M.y (run M w (M.x + v)) + c * f (run M w (M.x + v)) = _
    change f (run M w (M.x + v)) = 1 at hg
    rw [hg, mul_one, show c = _ from rfl, add_sub_cancel]

theorem free_input (w : List A) {v : X} (hv : v ∈ ker M.K)
    (ho : run M w v ∉ ker M.y) : freeWord M w := by
  have hn : M.y (run M w v) ≠ 0 := fun h => ho (mem_ker.mpr h)
  intro b
  let c := (b - answer M w) / M.y (run M w v)
  refine ⟨adjust M (M.x + c • v) M.y, ?_, rfl, rfl, rfl, ?_⟩
  · have hr : M.K (M.x + c • v) = M.K M.x := by
      rw [map_add, map_smul, mem_ker.mp hv, smul_zero, add_zero]
    unfold observe adjust
    dsimp
    rw [hr]
  · rw [answer, run_adjust]
    change M.y (run M w (M.x + c • v)) = _
    rw [map_add, map_smul, map_add, map_smul, smul_eq_mul]
    exact (congrArg (M.y (run M w M.x) + ·) (div_mul_cancel₀ _ hn)).trans
      (add_sub_cancel _ _)

theorem obstruction {n : ℕ} (h : ¬ certified M n) :
    ∃ w : List A, w.length ≤ n ∧ freeWord M w := by
  have h' : ¬ ((∀ w : List A, w.length ≤ n →
      ∀ v ∈ ker M.K, run M w (M.x + v) ∈ range M.J) ∧
      (∀ w : List A, w.length ≤ n → ∀ v ∈ ker M.K, run M w v ∈ ker M.y)) :=
    fun ⟨ha, hb⟩ => h ⟨(possible_le _ _ _).mpr ha, (tower_le _ _ _ _).mpr hb⟩
  rcases not_and_or.mp h' with ha | hb
  · push Not at ha
    obtain ⟨w, hw, v, hv, ho⟩ := ha
    exact ⟨w, hw, free_output M w hv ho⟩
  · push Not at hb
    obtain ⟨w, hw, v, hv, ho⟩ := hb
    exact ⟨w, hw, free_input M w hv ho⟩

end Response
