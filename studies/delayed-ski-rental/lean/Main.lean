import Examples
import Vertices
import Calendar
/-! Main results connecting the entire policy classification back to
causal stopping on arbitrary finite seasons. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

variable {α : Type*} [Fintype α] {c : Channel α} {p : ℕ → ℝ}

theorem game_solution (c : Channel α) (hb : 0 < b) :
    ∃ r, Critical b (loss c) r ∧ 1 < r ∧ r ≤ limitRatio b ∧
      (∀ s, Critical b (loss c) s → s = r) ∧
      (∀ s, (∃ p, Robust c b s p) ↔ r ≤ s) ∧
      Robust c b r (cap b (fill b (loss c) r (active b (loss c) r))) ∧
      (∀ h ≤ b, 0 ≤ mix b (loss c) r h) ∧ mass (mix b (loss c) r) (b+1) = 1 ∧
      ∀ p, Plan p → 0 ≤ ∑ h ∈ range (b+1), play c b r p h * mix b (loss c) r h := by
  have l := channel_law c b
  obtain ⟨r,hc,hmax⟩ := critical_exists l hb
  obtain ⟨hp,⟨hn,hm⟩,hd⟩ := saddle hb hc (active_profile l hb r)
  exact ⟨r,hc,critical_gt hc,hmax,fun _ hs => critical_unique l hb hs hc,
    competitive hb hc,hp,hn,hm,hd⟩

theorem no_tail (hp : Plan p) (he : mass p (b+1) = 1) (hi : b < i) : p i = 0 := by
  have hh : mass p (b+1) ≤ mass p i :=
    sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun j _ _ => hp.pos j)
  have hu := hp.sub (i+1)
  rw [he] at hh
  rw [mass_succ] at hu
  exact le_antisymm (by linarith only [hh,hu]) (hp.pos i)

theorem optimal_iff (hb : 0 < b) (hc : Critical b (loss c) r) :
    Robust c b r p ↔ ∃ A, Profile b (loss c) r A ∧ p = cap b (fill b (loss c) r A) := by
  have l := channel_law c b
  constructor
  · intro hw
    have hx := optimal_pack hb hc hw
    have hm := optimal_capped hb hc hw
    refine ⟨_,encode_profile l hb hc hx hm,?_⟩
    funext i
    rw [cap]
    split
    · exact (fill_encode l hb hc hx hm ‹_›).symm
    · exact no_tail hw.1 hm (lt_of_not_ge ‹_›)
  · rintro ⟨A,ha,rfl⟩
    exact (saddle hb hc ha).1

/-- No further horizons are needed even to refute a proposed suboptimal ratio. -/
theorem finite_defeat (hb : 0 < b) (hc : Critical b (loss c) r)
    (hs : s < r) (hp : Plan p) :
    ∃ h ≤ b, 0 < play c b s p h := by
  have l := channel_law c b
  have hu : ¬ Wins b (loss c) s := by
    intro hw
    exact (strict_above l hb hw hs).ne hc.2.symm
  by_contra! hf
  apply hu
  refine ⟨_,⟨fun i _ => compress_pos hp b i,fun h hh => ?_⟩,compress_mass b p⟩
  have ht := (play_lower c b s hp hh).trans (hf h hh)
  split at ht
  · linarith only [ht,hp.sub (b+1)]
  · exact sub_nonpos.mp ((add_zero _).symm.le.trans ht)

theorem binary_channel_realization (hb : 0 < b) (A T : ℕ → Prop) (ha : A b)
    (hd : ∀ i ≤ b, T i → ¬ A i) :
    ∃ (c : Channel Bool) (r : ℝ), Critical b (loss c) r ∧
      (∀ i ≤ b, (0 < price b (loss c) r i ↔ A i) ∧ (Tie b (loss c) r i ↔ T i)) ∧
      (∀ p, Robust c b r p → ∀ i ≤ b, (A i → 0 < p i) ∧ (0 < p i → A i ∨ T i)) ∧
      ∀ f : ℕ → ℝ, (∀ i ≤ b, T i → 0 ≤ f i ∧ f i ≤ 1) →
        ∃ p, Robust c b r p ∧ ∀ i ≤ b, T i → encode b (loss c) r p i = f i := by
  obtain ⟨r,hc,_⟩ := critical_exists (channel_law (screen b A) b) hb
  obtain ⟨q,hq,hr,_,he⟩ := inverse_design hb A T ha hd hc
  let c := lottery b q hq
  have l := channel_law c b
  refine ⟨c,r,hr,he,?_,?_⟩
  · intro p hp i hi
    have hx := optimal_pack hb hr hp
    have hm := optimal_capped hb hr hp
    have hf := encode_profile l hb hr hx hm
    constructor
    · intro h
      rw [← encode_pos l hb hr hx hm hi,hf.active i hi ((he i hi).1.mpr h)]
      exact zero_lt_one
    · intro h
      rcases ((price_cover l hb r).pos i hi).eq_or_lt with e | h'
      · exact Or.inr ((he i hi).2.mp ⟨e.symm,hf.tight _ hi
          ((encode_pos l hb hr hx hm hi).mpr h)⟩)
      · exact Or.inl ((he i hi).1.mp h')
  · intro f hf
    obtain ⟨x,hx,hm,hg⟩ := tie_realization l hb hr f (fun i hi h =>
      hf i hi ((he i hi).2.mp h))
    refine ⟨_,robust_cap hr.1 hx hm,fun i hi h => ?_⟩
    rw [← hg i hi ((he i hi).2.mpr h),encode,encode,free,free,
      prior_congr b (loss c) r (x := cap b x) (y := x) (i := i)
        (fun j hj => ite_eq_left (hj.le.trans hi)),cap,ite_eq_left hi]

end Ski
