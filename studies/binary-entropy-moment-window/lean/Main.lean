import Capacity

/-! Alphabet constraints, extremizers and quantitative losses on one domain.
The variance is strictly between zero and the endpoint maximum. -/
open Set
noncomputable section
namespace Moment

variable {W : Window} {m r z : ℝ}

theorem fixed_skew (hr : r ≠ 0)
    (h : ∀ x ∈ Icc (-W.a) W.b, lin m r x ∈ Icc 0 1)
    (hz : z ∈ band W) (y : ℝ) :
    let f := entropy m r
    ((∃ M, Slice W z M ∧ size M ≤ 2 ∧ avg M f = y) ↔ y = high W f z) ∧
    ((∃ M, Slice W z M ∧ size M ≤ 3 ∧ avg M f = y) ↔
      y ∈ Icc (low W f z) (high W f z)) :=
  ⟨slice_two hz _ y,slice_range hz (entropy_control hr h) y⟩

theorem channel_frontier (hr : r ≠ 0) (hs : 2*m+r*(W.b-W.a)=1)
    (h : ∀ x ∈ Icc (-W.a) W.b, lin m r x ∈ Icc 0 1) :
    let f := entropy m r
    let u := W.b-W.a
    let l := clipped W
    (∀ y, realizes W f 2 y ↔ y ∈ Icc (threshold W f) (high W f u)) ∧
    (∀ y, realizes W f 3 y ↔ y ∈ Icc (low W f l) (high W f u)) ∧
    (realizes W f 2 (low W f l) ↔
      2*W.v ≤ W.a*(W.b-W.a) ∨ 2*W.v ≤ W.b*(W.a-W.b)) ∧
    (∀ M, Fits W M →
      low W f l + modulus r*avg M (pinned W l) ≤ avg M f ∧
      avg M f + modulus r*avg M (square W u) ≤ high W f u) := by
  have hf := entropy_control hr h
  obtain ⟨hu,hl⟩ := optimal_symmetric hr hs h
  exact ⟨two_range hf hu,three_range hf hu hl,(floor_two hf hl).trans (clip_edge W),
    fun _ hm => global_defects hf hu hl hm⟩

theorem posterior_channel (hw : W.a+W.b = 1)
    {e : ℝ} (he : e ∈ Icc (0:ℝ) 1) (hn : e ≠ 1/2) :
    let f := entropy (e+(1-2*e)*W.a) (1-2*e)
    Apex W f (W.b-W.a) ∧ FloorAt W f (clipped W) ∧
    (realizes W f 2 (low W f (clipped W)) ↔
      2*W.v ≤ W.a*(W.b-W.a) ∨ 2*W.v ≤ W.b*(W.a-W.b)) := by
  have hr : 1-2*e ≠ 0 := by intro h;apply hn;linarith
  have hs : 2*(e+(1-2*e)*W.a)+(1-2*e)*(W.b-W.a)=1 := by
    linear_combination (1-2*e)*hw
  have h : ∀ x ∈ Icc (-W.a) W.b, lin (e+(1-2*e)*W.a) (1-2*e) x ∈ Icc 0 1 := by
    intro x hx
    have h1 : 0 ≤ W.a+x := by linarith [hx.1]
    have h2 : 0 ≤ 1-(W.a+x) := by linarith [hx.2]
    have ht := sub_nonneg.mpr he.2
    unfold lin
    constructor
    · linarith [mul_nonneg h1 ht,mul_nonneg h2 he.1]
    linarith [mul_nonneg h2 ht,mul_nonneg h1 he.1]
  obtain ⟨hu,hl⟩ := optimal_symmetric hr hs h
  exact ⟨hu,hl,(channel_frontier hr hs h).2.2.1⟩
end Moment
