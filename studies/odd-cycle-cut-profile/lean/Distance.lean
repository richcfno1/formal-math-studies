import UpperStability

/-! Optimize over all two-colorings. The loss counts an edge only once. -/

namespace OddCut

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ} {d : ℝ} {a : V → I}

theorem min_cut (w : V → ℝ) (A : V → V → ℝ) :
    ∃ b, ∀ c, loss w A b ≤ loss w A c := by
  obtain ⟨b,_,hb⟩ := exists_min_image univ (loss w A) univ_nonempty
  exact ⟨b, fun c => hb c (mem_univ _)⟩

def distance (w : V → ℝ) (A : V → V → ℝ) : ℝ :=
  loss w A (Classical.choose (min_cut w A))

theorem distance_attained (w : V → ℝ) (A : V → V → ℝ) :
    ∃ b, loss w A b = distance w A := ⟨_, rfl⟩

theorem distance_le (w : V → ℝ) (A : V → V → ℝ) (b : V → Bool) :
    distance w A ≤ loss w A b := Classical.choose_spec (min_cut w A) b

theorem distance_bounds (h : Dense w A d) (ht : 3 < 8*d) :
    5*d ≤ 2 ∧ (3*d-1)^2 ≤ distance w A ∧ distance w A ≤ 1/25 := by
  obtain ⟨_,ha⟩ := extend h ht
  obtain ⟨b,hb⟩ := model_upper ha
  exact ⟨degree_limit ha, lower h ht _, (distance_le w A b).trans hb⟩

theorem distance_min (h : RingModel w A a d) (hd : 0 < low d) :
    distance w A = low d^2 ↔ A = full a ∧ ∃ i, size w a = bottom d i := by
  rw [← model_min_iff h hd]
  constructor
  · intro he
    obtain ⟨b,hb⟩ := distance_attained w A
    exact ⟨b,hb.trans he⟩
  · rintro ⟨b,hb⟩
    exact le_antisymm ((distance_le w A b).trans_eq hb) (model_lower h hd.le _)

theorem distance_max (h : RingModel w A a d) (ht : 3 ≤ 8*d) :
    distance w A = 1/25 ↔ A = full a ∧ size w a = balanced := by
  rw [← model_max_iff h ht]
  constructor
  · intro he b
    exact he.ge.trans (distance_le w A b)
  · intro hb
    obtain ⟨c,hc⟩ := model_upper h
    exact le_antisymm ((distance_le w A c).trans hc) (hb _)

theorem endpoints (h : Dense w A d) (ht : 3 < 8*d) :
    ∃ a, RingModel w A a d ∧
      (distance w A = low d^2 ↔ A = full a ∧ ∃ i, size w a = bottom d i) ∧
      (distance w A = 1/25 ↔ A = full a ∧ size w a = balanced) := by
  obtain ⟨a,ha⟩ := extend h ht
  exact ⟨a,ha,distance_min ha (by unfold low; linarith),distance_max ha ht.le⟩

/-- Both stability estimates hold in the very same partition. -/
theorem stability (h : Dense w A d) (ht : 3 < 8*d) :
    ∃ a i, RingModel w A a d ∧
      low d * discrepancy (size w a) (bottom d i) ≤ 8*(distance w A - low d^2) ∧
      low d * missing w A a ≤ 4*high d*(distance w A - low d^2) ∧
      discrepancy (size w a) balanced ≤ 150*(1/25-distance w A) ∧
      4 * missing w A a ≤ 25*(1/25-distance w A) := by
  obtain ⟨a,ha⟩ := extend h ht
  obtain ⟨b,hb⟩ := distance_attained w A
  obtain ⟨i,h1,h2⟩ := lower_stability ha (by unfold low; linarith) b
  rw [hb] at h1 h2
  exact ⟨a,i,ha,h1,h2,upper_stability ha ht.le (distance_le w A)⟩

end
end OddCut
