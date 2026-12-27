import Extremal
import Prox

noncomputable section
namespace Fusion
variable {ι : Type*}
variable [Fintype ι] (M : Mass ι) (G H : Graph ι)

variable (i j : ι)

theorem one_side (y : ι → ℝ) (h : prox M G y j < prox M G y i) :
    prox M G y i - prox M G y j + margin M G i j ≤ y i - y j := by
  obtain ⟨q,hq⟩ := optimal_flow M G y
  have a := congrFun hq.2 i
  have b := congrFun hq.2 j
  unfold shift at a b
  linarith only [a,b,margin_bound M G i j hq.1 h]

theorem realize (hne : i ≠ j) {d : ℝ} (hd : 0 < d) :
    ∃ y, y i - y j = d + margin M G i j ∧
      prox M G y i = d ∧ prox M G y j = 0 := by
  let x := stairs M G i j d
  let q := G.greedy x
  have ht : G.tight q x := G.greedy_tight x
  refine ⟨shift M x q,?_,?_⟩
  · obtain ⟨ha,hb⟩ := stair_ends M G i j hne d
    rw [sharp_margin M G i j hne hd ht]
    unfold shift x
    rw [ha,hb]
    ring
  rw [inverse M G x q ht]
  exact stair_ends M G i j hne d

def jump (y : ι → ℝ) := max (prox M G y i - prox M G y j) 0

theorem envelope_le (y : ι → ℝ) :
    jump M G i j y ≤ max (y i - y j - margin M G i j) 0 := by
  refine max_le ?_ (le_max_right ..)
  rcases lt_or_ge (prox M G y j) (prox M G y i) with h|h
  · exact le_trans (by linarith only [one_side M G i j y h]) (le_max_left ..)
  exact le_trans (sub_nonpos.mpr h) (le_max_right ..)

open Classical in
theorem envelope (hne : i ≠ j) (a : ℝ) :
    IsGreatest {b | ∃ y, y i - y j = a ∧ jump M G i j y = b}
      (max (a - margin M G i j) 0) := by
  constructor
  · rcases lt_or_ge (margin M G i j) a with h|h
    · obtain ⟨y,hy,hi,hj⟩ := realize M G i j hne (sub_pos.mpr h)
      exact ⟨y,by linarith,by simp [jump,hi,hj]⟩
    let y : ι → ℝ := fun k => if k = i then a else 0
    have e : y i - y j = a := by simp [y,hne.symm]
    refine ⟨y,e,le_antisymm (by simpa only [e] using envelope_le M G i j y) ?_⟩
    rw [max_eq_right (sub_nonpos.mpr h)]
    exact le_max_right ..
  rintro b ⟨y,rfl,rfl⟩
  exact envelope_le M G i j y

def respects := ∀ y, prox M G y j < prox M G y i → y j < y i

theorem respects_iff (hne : i ≠ j) : respects M G i j ↔ 0 ≤ margin M G i j := by
  constructor
  · intro h
    by_contra! ht
    obtain ⟨y,he,hi,hj⟩ := realize M G i j hne (neg_pos.mpr ht)
    have hn := h y (by rw [hi,hj]; linarith)
    linarith
  intro hm y hy
  linarith only [hm,one_side M G i j y hy,hy]

end Fusion
