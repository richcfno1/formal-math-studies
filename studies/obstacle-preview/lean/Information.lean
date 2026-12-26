import Network

namespace Preview
variable {ι : Type*}

/-- Decision trees with arbitrary real branches. The output is a whole vector. -/
inductive Reads : ℕ → ((ι → ℝ) → ι → ℝ) → Prop where
  | stop (k : ℕ) (v : ι → ℝ) : Reads k (fun _ => v)
  | query {k : ℕ} (i : ι) (t : ℝ → (ι → ℝ) → ι → ℝ)
      (h : ∀ a, Reads k (t a)) : Reads (k+1) (fun y => t (y i) y)

def Uses (S : Finset ι) (A : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ y z, (∀ i ∈ S, y i = z i) → A y = A z

variable [DecidableEq ι] {S : Finset ι} {k : ℕ} {A : (ι → ℝ) → ι → ℝ}

/-- Simulation of a fixed design by a bounded-depth decision tree. -/
theorem simulation (hS : S.card ≤ k) (h : Uses S A) : Reads k A := by
  induction k generalizing S A with
  | zero =>
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    have hc : A = fun _ => A 0 := funext fun y => h y 0 (by simp [he])
    rw [hc]
    exact .stop _ _
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with he|⟨i,hi⟩
    · have hc : A = fun _ => A 0 := funext fun y => h y 0 (by simp [he])
      rw [hc]
      exact .stop _ _
    let t := fun a (y : ι → ℝ) => A (Function.update y i a)
    have ht : ∀ a, Reads k (t a) := by
      intro a
      apply ih (S := S.erase i)
      · rw [Finset.card_erase_of_mem hi]
        omega
      intro y z hz
      apply h
      intro j hj
      by_cases heq : j = i
      · simp [heq]
      simp [Function.update_of_ne heq,hz j (Finset.mem_erase.mpr ⟨heq,hj⟩)]
    have he : A = fun y => t (y i) y := by
      ext y
      simp [t]
    rw [he]
    exact .query i t ht

/-- Each tree is constant on the cylinder of readings zero on its zero path. -/
theorem zero_path (h : Reads k A) :
    ∃ S : Finset ι, S.card ≤ k ∧ ∀ y, (∀ i ∈ S, y i = 0) → A y = A 0 := by
  induction h with
  | stop k v => exact ⟨∅, by simp, fun _ _ => rfl⟩
  | @query k i t _ ih =>
    obtain ⟨S,hS,he⟩ := ih 0
    refine ⟨insert i S, (Finset.card_insert_le ..).trans (Nat.succ_le_succ hS),?_⟩
    intro y hy
    change t (y i) y = t 0 0
    rw [hy i (Finset.mem_insert_self ..)]
    exact he y (fun j hj => hy j (Finset.mem_insert_of_mem hj))

end Preview
