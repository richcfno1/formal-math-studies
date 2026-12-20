import Policy

open Finset
namespace Clusteron
noncomputable section

open scoped Classical

/-- A hitting-probability function for the shadow F_(n,r) receives the
terminal indicator or else the equally weighted mean over legal moves. -/
def UniformRule (n r : ℕ) (p : State → ℚ) : Prop :=
  (∀ h, Valid n h → choices n h = ∅ →
    p h = if Shadow n h r then 1 else 0) ∧
  (∀ h, Valid n h → choices n h ≠ ∅ →
    p h = (∑ k ∈ choices n h, p (move h k)) / (choices n h).card)

theorem flat_rooms (i : ℕ) : room flat i = i := by
  unfold room flat
  omega

theorem uniform_exists {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n-1) :
    ∃ p, UniformRule n r p := by
  exact ⟨fun h => chance n h r,
    fun _ v e => chance_final v e (mem_Ico.mpr ⟨hr,by omega⟩),
    fun _ v e => chance_step v e r⟩

theorem journal {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n-1)
    (p : State → ℚ) (hp : UniformRule n r p) :
    p flat = 1 / ((n-1:ℕ):ℚ) := by
  rw [chance_unique (mem_Ico.mpr ⟨hr,show r < n by omega⟩) p hp.1 hp.2 (valid_flat hn)]
  exact conjecture_7_1 hn hr hrn

theorem extension {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n-1)
    (p : State → ℚ)
    (done : ∀ h, Valid n h → choices n h = ∅ →
      p h = if Shadow n h r then 1 else 0)
    (step : ∀ h, Valid n h → choices n h ≠ ∅ → Balanced n h p) :
    p flat = 1 / ((n-1:ℕ):ℚ) := by
  rw [balanced_unique hn (mem_Ico.mpr ⟨hr,by omega⟩) p done step (valid_flat hn)]
  exact conjecture_7_1 hn hr hrn

end
end Clusteron
