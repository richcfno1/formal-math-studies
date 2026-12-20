import RunLaw

open Finset
namespace Clusteron
noncomputable section

open scoped Classical

def Balanced (n : ℕ) (h : State) (p : State → ℚ) : Prop :=
  ∃ w : ℤ → ℚ, (∀ g, 0 ≤ w g) ∧
    (∑ k ∈ choices n h, w (key h k)) = 1 ∧
    p h = ∑ k ∈ choices n h, w (key h k) * p (move h k)

theorem run_chance {n r : ℕ} (hn : 2 ≤ n) {h : State} (v : Valid n h) (g : ℤ)
    (hr : r ∈ Ico 1 n) :
    (∑ k ∈ inRun n h g, chance n (move h k) r) =
      ∑ _k ∈ inRun n h g, chance n h r := by
  unfold chance
  rw [sum_comm,sum_comm (s := inRun n h g)]
  exact sum_congr rfl fun d hd => run_law hn v g hd hr

theorem chance_weighted {n r : ℕ} (hn : 2 ≤ n) {h : State} (v : Valid n h)
    (hr : r ∈ Ico 1 n) (w : ℤ → ℚ) (hw : (∑ k ∈ choices n h, w (key h k)) = 1) :
    (∑ k ∈ choices n h, w (key h k) * chance n (move h k) r) = chance n h r := by
  let s := (choices n h).image (key h)
  have hs (k : ℕ) (hk : k ∈ choices n h) : key h k ∈ s := mem_image_of_mem _ hk
  calc
    _ = ∑ k ∈ choices n h, w (key h k) * chance n h r := by
      rw [← sum_fiberwise_of_maps_to hs,← sum_fiberwise_of_maps_to hs
        (fun k => w (key h k) * chance n h r)]
      refine sum_congr rfl fun g _ => ?_
      calc
        _ = w g * ∑ k ∈ inRun n h g, chance n (move h k) r := by
          rw [mul_sum]
          exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]
        _ = _ := by
          rw [run_chance hn v g hr,mul_sum]
          exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]
    _ = _ := by rw [← sum_mul,hw,one_mul]

theorem balanced_unique {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ Ico 1 n)
    (p : State → ℚ)
    (done : ∀ h, Valid n h → choices n h = ∅ →
      p h = if Shadow n h r then 1 else 0)
    (step : ∀ h, Valid n h → choices n h ≠ ∅ → Balanced n h p)
    {h : State} (v : Valid n h) : p h = chance n h r := by
  refine valid_induction (P := fun h => p h = chance n h r) ?_ ?_ h v
  · intro h v e
    rw [chance_final v e hr,done _ v e]
  · intro h v e ih
    obtain ⟨w,_,hw,he⟩ := step _ v e
    rw [he,← chance_weighted hn v hr w hw]
    exact sum_congr rfl fun k hk => by rw [ih _ hk]

end
end Clusteron
