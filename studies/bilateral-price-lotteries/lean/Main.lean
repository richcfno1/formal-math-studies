import Asymptotic
import SharpPack
import ThreeSlots

/-! Bilateral trade lotteries. The two inverse design problems and
the optimal asymptotic regret with freely chosen probabilities. -/

namespace Trade
open Finset
noncomputable section

variable {m n i j k : ℕ} {p q : ℕ → ℝ} {R : ℝ}
open Real Filter Topology

theorem fixed_probabilities (hq : Grid m q) :
    (Design m q R ↔ value m q ≤ R) ∧
    IsLeast {r | Design m q r} (value m q) ∧
    Grid (m+1) (greatest q (value m q)) ∧
    Cap m (greatest q (value m q)) q (value m q) :=
  ⟨(value_iff hq).symm,optimum hq⟩

theorem fixed_prices (hm : 0 < m) (hp : Grid (m+1) p) :
    (Reweight m p R ↔ 1/4 ≤ R ∧ Gaps m p R ∧ Short m p R 5) ∧
    (Reweight m p R → Grid m (requiredMass m p R) ∧ Cap m p (requiredMass m p R) R) := by
  refine ⟨five_test hm hp,fun h => ?_⟩
  obtain ⟨hr,hg,ha⟩ := h.test hp
  exact ⟨ha.grid hm,ha.cap hp hm (by linarith) hg⟩

theorem five_sharp :
    ∃ p, Grid 6 p ∧ Gaps 5 p (303/1000) ∧ Short 5 p (303/1000) 4 ∧
      ¬ Reweight 5 p (303/1000) :=
  ⟨Example.prices,Example.grid,Example.gaps,Example.four,Example.need_five⟩

theorem low_counts : best 1 = 1/2 ∧ best 2 = 1/3 := by
  have hl := joint_barrier (m := 1) (by decide)
  have hu := (minimum (m := 1) (by decide)).2 (seeds_member (by decide))
  have hl' := joint_barrier (m := 2) (by decide)
  have hu' := (minimum (m := 2) (by decide)).2 (seeds_member (by decide))
  have ht : halfStep 1 = π/4 := by norm_num [halfStep]
  have ht' : halfStep 2 = π/6 := by norm_num [halfStep]
  rw [barrier,ht,tan_pi_div_four] at hl
  rw [barrier,ht',tan_pi_div_six,level,div_pow,sq_sqrt (by norm_num)] at hl'
  norm_num [level,seedValue] at hl hu hl' hu'
  constructor <;> linarith

theorem three_lotteries : Small.Root (best 3) ∧
    (∀ r, Small.Root r → r = best 3) ∧
    (∀ p q, Grid 4 p → Grid 3 q → (Cap 3 p q (best 3) ↔ Small.pattern (best 3) p q)) ∧
    (∀ x z, Small.Ends (best 3) x z →
      ∃ p q, Grid 4 p ∧ Grid 3 q ∧ q 1 = x ∧ 1-q 2 = z ∧ Cap 3 p q (best 3)) :=
  ⟨Small.optimum_root,fun _ h => (Small.quartic h).symm,
    fun _ _ => Small.classification Small.optimum_root,
    fun _ _ => Small.realize Small.optimum_root⟩

theorem menu_comparison (hm : 0 < m) :
    IsLeast (budgets m) (best m) ∧
    barrier m ≤ best m ∧ best (m+8) ≤ barrier m ∧
    (3 ≤ m → barrier m < best m) ∧
    IsLeast {R | Design m (evenGrid m) R} (seedValue m) :=
  ⟨minimum hm,joint_barrier hm,joint_upper hm,joint_strict,(seed_optimal hm).1⟩

theorem rates :
    Tendsto (fun m : ℕ => (m:ℝ)^2 * (best m - 1/4)) atTop (𝓝 (π^2/16)) ∧
    Tendsto (fun m : ℕ => m * (seedValue m - 1/4)) atTop (𝓝 (1/4 : ℝ)) :=
  ⟨best_limit,seed_limit⟩

end
end Trade
