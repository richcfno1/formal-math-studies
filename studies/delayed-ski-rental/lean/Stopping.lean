import Channel
import Policies
/-! Reduction without a finite-horizon assumption on buyer policies.
A law p may put the missing mass at infinity. For a silent deadline h
every threshold above h, even infinity, has the same payoff. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

structure Plan (p : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  sub : ∀ n, mass p n ≤ 1

variable {α : Type*} [Fintype α] {c : Channel α} {p : ℕ → ℝ}

def gap (c : Channel α) (b : ℕ) (r : ℝ) (p : ℕ → ℝ) (h : ℕ) (f : ℕ → α → ℕ) :=
  (∑ i ∈ range (h+1), deficit c b r i f * p i) + base b r h * (1 - mass p (h+1))

def Robust (c : Channel α) (b : ℕ) (r : ℝ) (p : ℕ → ℝ) : Prop :=
  Plan p ∧ ∀ h f, Causal c h f → gap c b r p h f ≤ 0

def reduced (c : Channel α) (b : ℕ) (r : ℝ) (p : ℕ → ℝ) (h : ℕ) :=
  base b r h + ∑ i ∈ range (h+1), ((b:ℝ) + i - h + r * loss c (min h b) i) * p i

theorem gap_attack (c : Channel α) (b : ℕ) (r : ℝ) (p : ℕ → ℝ) (h : ℕ) :
    gap c b r p h (attack c h) = reduced c b r p h := by
  rw [gap, reduced]
  have he :
      (∑ i ∈ range (h+1), deficit c b r i (attack c h) * p i) =
      ∑ i ∈ range (h+1), (base b r h * p i +
        ((b:ℝ) + i - h + r * loss c (min h b) i) * p i) := by
    refine sum_congr rfl fun i hi => ?_
    rw [attack_deficit c b r (mem_days.mp hi), add_mul]
  rw [he, sum_add_distrib, ← mul_sum, mass]
  ring

theorem robust_iff (hr : 0 ≤ r) (hp : Plan p) :
    Robust c b r p ↔ ∀ h, reduced c b r p h ≤ 0 := by
  constructor
  · intro hw h
    rw [← gap_attack]
    exact hw.2 _ _ (attack_causal c h)
  · intro hw
    refine ⟨hp, fun h f hf => ?_⟩
    have hu := hw h
    rw [← gap_attack] at hu
    refine le_trans ?_ hu
    unfold gap
    exact add_le_add_left (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (attack_worst c hf b i hr) (hp.pos i)) _

theorem early (c : Channel α) (r : ℝ) (p : ℕ → ℝ) (hh : h ≤ b) :
    reduced c b r p h = row b (loss c) r p h - rhs r h := by
  rw [reduced, base, opt, min_eq_left hh, row_prefix hh, rhs]
  have he :
      (∑ i ∈ range (h+1), entry b (loss c) r h i * p i) =
      ∑ i ∈ range (h+1), ((b:ℝ) + i - h + r * loss c h i) * p i := by
    refine sum_congr rfl fun i hi => ?_
    rw [entry, ite_eq_left (mem_days.mp hi)]
  rw [he]
  ring

def cap (b : ℕ) (x : ℕ → ℝ) (i : ℕ) := if i ≤ b then x i else 0

def compress (b : ℕ) (p : ℕ → ℝ) (i : ℕ) := if i < b then p i else 1 - mass p b

theorem prefix_eq (hh : h ≤ b) (he : ∀ i ≤ h, x i = y i) :
    row b L r x h = row b L r y h := by
  rw [row_prefix hh, row_prefix hh]
  exact sum_congr rfl fun i hi => by rw [he i (mem_days.mp hi)]

theorem capped_plan (hx : Pack b L r x) (hm : mass x (b+1) = 1) : Plan (cap b x) := by
  have hp (i : ℕ) : 0 ≤ cap b x i := by
    unfold cap
    split
    · exact hx.pos _ ‹_›
    · exact le_rfl
  refine ⟨hp,fun n => ?_⟩
  have hu : mass (cap b x) (b+1) = 1 := by
    rw [← hm]
    exact sum_congr rfl fun i hi => ite_eq_left (mem_days.mp hi)
  rcases le_total n (b+1) with h | h
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun i _ _ => hp i)).trans_eq hu
  · have he : mass (cap b x) (b+1) = mass (cap b x) n := by
      refine sum_subset (range_mono h) fun i _ hi => ?_
      exact ite_eq_right (mt mem_days.mpr hi)
    exact he.ge.trans hu.le

theorem compress_mass (b : ℕ) (p : ℕ → ℝ) : mass (compress b p) (b+1) = 1 := by
  have he : mass (compress b p) b = mass p b :=
    sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  rw [mass_succ, he, compress, ite_eq_right (lt_irrefl b)]
  ring

theorem compress_pos (hp : Plan p) (b i : ℕ) : 0 ≤ compress b p i := by
  rw [compress]
  split
  · exact hp.pos i
  · exact sub_nonneg.mpr (hp.sub b)

theorem late (c : Channel α) (r : ℝ) (hh : b ≤ h) (hm : mass x (b+1) = 1) :
    reduced c b r (cap b x) h = row b (loss c) r x b - rhs r b := by
  rw [reduced, base, opt, min_eq_right hh]
  have he :
      (∑ i ∈ range (h+1), ((b:ℝ) + i - h + r * loss c b i) * cap b x i) =
        row b (loss c) r x b + ((b:ℝ) - h)*mass x (b+1) := by
    rw [row, mass, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ i ∈ range (b+1), ((b:ℝ) + i - h + r * loss c b i) * cap b x i := by
        symm
        refine sum_subset (range_mono (Nat.succ_le_succ hh)) fun i _ hi => ?_
        rw [cap, ite_eq_right (mt mem_days.mpr hi), mul_zero]
      _ = _ := by
        refine sum_congr rfl fun i hi => ?_
        rw [cap, ite_eq_left (mem_days.mp hi), entry, ite_eq_left (mem_days.mp hi)]
        ring
  rw [he, hm, rhs]
  ring

theorem robust_cap (hr : 1 ≤ r) (hx : Pack b (loss c) r x) (hm : mass x (b+1) = 1) :
    Robust c b r (cap b x) := by
  apply (robust_iff (zero_le_one.trans hr) (capped_plan hx hm)).mpr
  intro h
  rcases le_total h b with hh | hh
  · rw [early c r _ hh, prefix_eq (x := cap b x) (y := x) hh
      (fun _ hi => ite_eq_left (hi.trans hh))]
    exact sub_nonpos.mpr (hx.fits h hh)
  · rw [late c r hh hm]
    exact sub_nonpos.mpr (hx.fits _ le_rfl)

theorem early_compress (c : Channel α) (r : ℝ) (p : ℕ → ℝ) (hh : h < b) :
    reduced c b r p h = row b (loss c) r (compress b p) h - rhs r h := by
  rw [early c r _ hh.le, prefix_eq (x := compress b p) (y := p) hh.le
      (fun _ hi => ite_eq_left (hi.trans_lt hh))]

/-- The extra day above twice b detects *all* mass past b, including
buyers who might never purchase. -/
theorem tail_penalty (c : Channel α) (b : ℕ) (r : ℝ) (hp : Plan p) :
    row b (loss c) r (compress b p) b - rhs r b + (1 - mass p (b+1)) ≤
      reduced c b r p (2*b+1) := by
  let g := fun i : ℕ => ((b:ℝ) + i - (↑(2*b+1 : ℕ):ℝ) + r * loss c b i) * p i
  have hv : ∑ i ∈ range (b+1), g i ≤ ∑ i ∈ range (2*b+1+1), g i := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intro i _ hi
    have h₀ := mt mem_days.mpr hi
    have ht : (b:ℝ) + 1 ≤ i := by exact_mod_cast (show b+1 ≤ i by omega)
    unfold g
    rw [loss_zero c (by omega)]
    push_cast
    exact mul_nonneg (by linarith only [ht]) (hp.pos i)
  rw [reduced, base, opt, min_eq_right (by omega : b ≤ 2*b+1)]
  apply le_trans _ (add_le_add_right hv _)
  have he : ∑ i ∈ range b, g i =
      prior b (loss c) r (compress b p) b - ((b:ℝ)+1)*mass p b := by
    rw [prior, mass, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [entry, ite_eq_left (mem_range.mp hi).le, compress, ite_eq_left (mem_range.mp hi)]
    unfold g
    push_cast
    ring
  have hf : g b = -p b := by
    unfold g
    rw [loss_zero c le_rfl]
    push_cast
    ring
  rw [sum_range_succ, hf, he, row_split (channel_law c b) le_rfl, mass_succ, rhs,
    show compress b p b = 1 - mass p b from ite_eq_right (lt_irrefl b)]
  push_cast
  exact le_of_eq (by ring)

theorem robust_pack (hw : Robust c b r p) : Pack b (loss c) r (compress b p) := by
  have hu (h : ℕ) : reduced c b r p h ≤ 0 := by
    rw [← gap_attack]
    exact hw.2 _ _ (attack_causal c h)
  refine ⟨fun i _ => compress_pos hw.1 b i, fun h hh => ?_⟩
  rcases hh.eq_or_lt with he | hlt
  · subst h
    have ht := (tail_penalty c b r hw.1).trans (hu (2*b+1))
    linarith only [ht,hw.1.sub (b+1)]
  · exact sub_nonpos.mp ((early_compress c r p hlt).symm.le.trans (hu h))

theorem optimal_capped (hb : 0 < b) (hc : Critical b (loss c) r)
    (hw : Robust c b r p) : mass p (b+1) = 1 := by
  have hy := complementary (robust_pack hw) (price_cover (channel_law c b) hb r)
    ((compress_mass b p).trans hc.2.symm)
  have ht := tail_penalty c b r hw.1
  rw [hy.2 _ le_rfl (price_end_pos hb _ _), sub_self, zero_add, ← gap_attack] at ht
  exact le_antisymm (hw.1.sub _) (sub_nonpos.mp
    (ht.trans (hw.2 _ _ (attack_causal c (2*b+1)))))

theorem optimal_pack (hb : 0 < b) (hc : Critical b (loss c) r)
    (hw : Robust c b r p) : Pack b (loss c) r p := by
  have he := optimal_capped hb hc hw
  rw [mass_succ] at he
  refine ⟨fun i _ => hw.1.pos i, fun h hh => ?_⟩
  have hx : ∀ i ≤ h, compress b p i = p i := by
    intro i hi
    rcases (hi.trans hh).eq_or_lt with e | t
    · subst i
      rw [compress, ite_eq_right (lt_irrefl b)]
      linarith only [he]
    · exact ite_eq_left t
  rw [← prefix_eq hh hx]
  exact (robust_pack hw).fits h hh

end Ski
