import Stopping
/-! An explicit distribution of finitely many causal attacks, and a
quantitative certificate against arbitrary unbounded purchase laws. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

variable {α : Type*} [Fintype α] {c : Channel α} {p : ℕ → ℝ}

def deadline (b h : ℕ) := if h < b then h else 2*b+1

def play (c : Channel α) (b : ℕ) (r : ℝ) (p : ℕ → ℝ) (h : ℕ) :=
  gap c b r p (deadline b h) (attack c (deadline b h))

def mix (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (h : ℕ) :=
  price b L r h / mass (price b L r) (b+1)

theorem price_mass_pos (l : Law b L) (hb : 0 < b) (r : ℝ) :
    0 < mass (price b L r) (b+1) :=
  sum_pos' (fun _ h => (price_cover l hb r).pos _ (mem_days.mp h))
    ⟨b,mem_days.mpr le_rfl,price_end_pos hb L r⟩

theorem mix_distribution (l : Law b L) (hb : 0 < b) (r : ℝ) :
    (∀ h ≤ b, 0 ≤ mix b L r h) ∧ mass (mix b L r) (b+1) = 1 := by
  have hp := price_mass_pos l hb r
  refine ⟨fun h hh => div_nonneg ((price_cover l hb r).pos h hh) hp.le, ?_⟩
  rw [mass]
  unfold mix
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self hp.ne'

theorem play_lower (c : Channel α) (b : ℕ) (r : ℝ) (hp : Plan p) (hh : h ≤ b) :
    row b (loss c) r (compress b p) h - rhs r h +
      (if h = b then 1 - mass p (b+1) else 0) ≤ play c b r p h := by
  rw [play, gap_attack, deadline]
  rcases hh.eq_or_lt with he | hlt
  · subst h
    rw [ite_eq_left rfl, ite_eq_right (lt_irrefl b)]
    exact tail_penalty c b r hp
  · rw [ite_eq_right hlt.ne, ite_eq_left hlt, add_zero, early_compress c r p hlt]

def penalty (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (p : ℕ → ℝ) :=
  ∑ i ∈ range (b+1), (col b L r (price b L r) i - 1) * compress b p i

theorem penalty_nonneg (l : Law b L) (hb : 0 < b) (r : ℝ) (hp : Plan p) :
    0 ≤ penalty b L r p :=
  sum_nonneg fun i hi => mul_nonneg
    (sub_nonneg.mpr ((price_cover l hb r).covers i (mem_days.mp hi)))
    (compress_pos hp b i)

theorem weighted_bound (c : Channel α) (hb : 0 < b) (r : ℝ) (hp : Plan p) :
    1 - score b (loss c) r + penalty b (loss c) r p +
      (1 - mass p (b+1)) * price b (loss c) r b ≤
      ∑ h ∈ range (b+1), play c b r p h * price b (loss c) r h := by
  let y := price b (loss c) r
  have hy := price_cover (channel_law c b) hb r
  have he : (∑ i ∈ range (b+1), col b (loss c) r y i * compress b p i) =
      penalty b (loss c) r p + 1 := by
    simp only [penalty, sub_mul, one_mul, sum_sub_distrib]
    change _ = _ - mass (compress b p) (b+1) + 1
    rw [compress_mass, sub_add_cancel]
  calc
    _ = ∑ h ∈ range (b+1), (row b (loss c) r (compress b p) h - rhs r h +
        (if h = b then 1 - mass p (b+1) else 0)) * y h := by
      simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, transpose_sum, he,
        ite_mul, zero_mul, sum_ite_eq', mem_days, le_refl, ↓reduceIte]
      unfold score cost penalty y
      ring
    _ ≤ _ := sum_le_sum fun h hh => mul_le_mul_of_nonneg_right
      (play_lower c b r hp (mem_days.mp hh)) (hy.pos h (mem_days.mp hh))

theorem mixed_lower (c : Channel α) (hb : 0 < b) (r : ℝ) (hp : Plan p) :
    (1 - score b (loss c) r) / mass (price b (loss c) r) (b+1) ≤
      ∑ h ∈ range (b+1), play c b r p h * mix b (loss c) r h := by
  simp only [mix, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (price_mass_pos (channel_law c b) hb r).le
  apply le_trans _ (weighted_bound c hb r hp)
  exact (le_add_of_nonneg_right (penalty_nonneg (channel_law c b) hb r hp)).trans
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hp.sub _))
      (price_end_pos hb _ _).le))

theorem robust_ge_one (hw : Robust c b r p) : 1 ≤ r := by
  have ht := (robust_pack hw).fits 0 (Nat.zero_le b)
  rw [row_split (channel_law c b) (Nat.zero_le b)] at ht
  simp only [prior,range_zero,sum_empty,zero_add,rhs,Nat.cast_zero,mul_one] at ht
  exact sub_nonneg.mp ((mul_nonneg (Nat.cast_nonneg b) (compress_pos hw.1 b 0)).trans ht)

theorem competitive (hb : 0 < b) (hc : Critical b (loss c) r) (s : ℝ) :
    (∃ p, Robust c b s p) ↔ r ≤ s := by
  have l := channel_law c b
  constructor
  · rintro ⟨p,hp⟩
    exact (threshold l hb hc (robust_ge_one hp)).mp ⟨_,robust_pack hp,compress_mass b p⟩
  · intro h
    have hs := hc.1.trans h
    obtain ⟨x,hx,hm⟩ := (threshold l hb hc hs).mpr h
    exact ⟨_,robust_cap hs hx hm⟩

theorem saddle (hb : 0 < b) (hc : Critical b (loss c) r)
    {A : ℕ → ℝ} (ha : Profile b (loss c) r A) :
    Robust c b r (cap b (fill b (loss c) r A)) ∧
    ((∀ h ≤ b, 0 ≤ mix b (loss c) r h) ∧ mass (mix b (loss c) r) (b+1) = 1) ∧
    ∀ p, Plan p → 0 ≤ ∑ h ∈ range (b+1), play c b r p h * mix b (loss c) r h := by
  have l := channel_law c b
  obtain ⟨hx,hm⟩ := critical_policy l hb hc ha
  refine ⟨robust_cap hc.1 hx hm, mix_distribution l hb r, fun p hp => ?_⟩
  have ht := mixed_lower c hb r hp
  rwa [hc.2, sub_self, zero_div] at ht

end Ski
