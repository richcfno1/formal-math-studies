import Synthesis
/-! A sharp transition under uniform independent revelation. Below the
transition the buyer law is a forced geometric progression. At the transition
every earlier day is optional; above it each is forbidden. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

variable {q : ℝ} {hq : Prob (fun _ => q)}

theorem saturation (hb : 0 < b) (hq : Prob (fun _ => q)) :
    Critical b (loss (lottery b (fun _ => q) hq)) (limitRatio b) ↔
      1 ≤ limitRatio b * q := by
  rw [terminal_critical_iff (channel_law _ b) hb]
  constructor
  · intro h
    have hu := h 0 (Nat.zero_le _)
    rw [lottery_entry hq le_rfl (Nat.zero_le _),Nat.cast_zero,sub_zero] at hu
    have hp : (0:ℝ) < b := by exact_mod_cast hb
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
      ((le_add_iff_nonneg_right _).mp hu) hp)
  · intro h i hi
    rw [lottery_entry hq le_rfl hi]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (Nat.cast_le.mpr hi)))

theorem subcritical_active (hb : 0 < b) (hq : Prob (fun _ => q))
    (hc : Critical b (loss (lottery b (fun _ => q) hq)) r)
    (low : limitRatio b * q < 1) (hi : i ≤ b) :
    0 < price b (loss (lottery b (fun _ => q) hq)) r i := by
  let L := loss (lottery b (fun _ => q) hq)
  have l : Law b L := channel_law _ b
  have hu := (threshold l hb hc (limit_ge b)).mp (limit_wins l)
  have hv := (mul_le_mul_of_nonneg_right hu (hq 0).1).trans_lt low
  obtain ⟨j,hj,hij,hp,hz⟩ := first_active hb L r hi
  rcases hij.eq_or_lt with he | hlt
  · subst j; exact hp
  · have hf : col b L r (price b L r) i < 1 := by
      refine column_drop l hb hj hp (fun k hk hki => le_antisymm (hz k hk hki)
        ((price_cover l hb r).pos k (hk.le.trans hj))) ?_
      intro k hk hjk
      unfold L
      rw [lottery_entry hq hk (hij.trans hjk),lottery_entry hq hk hjk]
      exact add_lt_add_right (mul_lt_mul_of_neg_left
        (sub_lt_sub_left (Nat.cast_lt.mpr hlt) _) (sub_neg.mpr hv)) _
    exact (hf.not_ge ((price_cover l hb r).covers i hi)).elim

theorem geometric_policy (hb : 0 < b) (hq : Prob (fun _ => q))
    (hc : Critical b (loss (lottery b (fun _ => q) hq)) r)
    (low : limitRatio b * q < 1)
    (hx : Pack b (loss (lottery b (fun _ => q) hq)) r x)
    (hm : mass x (b+1) = 1) (hi : i ≤ b) :
    x i = ((r-1)/b) * (1+(1-r*q)/b)^i := by
  let L := loss (lottery b (fun _ => q) hq)
  have l : Law b L := channel_law _ b
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have ht (i : ℕ) (hi : i ≤ b) : row b L r x i = rhs r i :=
    (complementary hx (price_cover l hb r) (hm.trans hc.2.symm)).2 i hi
      (subcritical_active hb hq hc low hi)
  have hr (k : ℕ) (hk : k ≤ b) : (b:ℝ) * x k = r-1 + (1-r*q)*mass x k := by
    cases k with
    | zero =>
      have h := ht 0 (Nat.zero_le _)
      rw [row_split l (Nat.zero_le _)] at h
      simpa [prior,rhs,mass] using h
    | succ k =>
      have he : prior b L r x (k+1) - row b L r x k =
          (r*q-1)*mass x (k+1) := by
        rw [prior,row_prefix (by omega : k ≤ b), ← sum_sub_distrib,mass,mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have hle := mem_days.mp hj
        unfold L
        rw [lottery_entry hq hk (mem_range.mp hj).le,lottery_entry hq (by omega) hle]
        push_cast
        ring
      have hu := ht _ hk
      rw [row_split l hk] at hu
      rw [ht k (by omega)] at he
      unfold rhs at he hu
      push_cast at hu
      linarith only [he,hu]
  induction i with
  | zero =>
    have h := hr 0 (Nat.zero_le _)
    simp only [pow_zero,mul_one,eq_div_iff hp.ne']
    simpa [mass,mul_comm] using h
  | succ i ih =>
    have hi' : i ≤ b := by omega
    rw [pow_succ, ← mul_assoc, ← ih hi']
    have h := hr _ hi
    rw [mass_succ] at h
    field_simp
    linarith only [h,hr i hi']

theorem geometric_root (hb : 0 < b) (hq : Prob (fun _ => q))
    (hc : Critical b (loss (lottery b (fun _ => q) hq)) r)
    (low : limitRatio b * q < 1) :
    ((r-1)/b) * ∑ i ∈ range (b+1), (1+(1-r*q)/b)^i = 1 := by
  obtain ⟨x,hx,hm⟩ := critical_wins (channel_law _ b) hb hc
  rw [mul_sum]
  apply Eq.trans _ hm
  exact sum_congr rfl fun _ h => (geometric_policy hb hq hc low hx hm (mem_days.mp h)).symm

theorem saturated_columns (hb : 0 < b) (hq : Prob (fun _ => q))
    (high : 1 ≤ limitRatio b * q) (hi : i < b) :
    let L := loss (lottery b (fun _ => q) hq)
    let r := limitRatio b
    price b L r i = 0 ∧ (Tie b L r i ↔ r*q = 1) := by
  let L := loss (lottery b (fun _ => q) hq)
  let r := limitRatio b
  let y := fun j => if j = b then 1 / (b:ℝ) else 0
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hc : Critical b L r := (saturation hb hq).mpr high
  have l : Law b L := channel_law _ b
  have hy : Cover b L r y := by
    refine ⟨fun j _ => ?_,fun j hj => ?_⟩
    · unfold y; split <;> positivity
    · have ht := (terminal_critical_iff l hb).mp hc j hj
      simp only [col,y,mul_ite,mul_zero,sum_ite_eq',mem_days,le_refl,↓reduceIte,
        ← div_eq_mul_one_div,le_div_iff₀ hp,one_mul]
      exact ht
  have he : cost b r y = 1 := by
    simp [cost,y,r,limit_rhs,mul_inv_cancel₀ hp.ne']
  have hz := (dual_unique l hb hc hy he hi.le).symm.trans
    (show y i = 0 from ite_eq_right hi.ne)
  refine ⟨hz,?_⟩
  change Tie b L r i ↔ r*q = 1
  rw [Tie,hz,← column_congr b L r i (fun _ h => dual_unique l hb hc hy he h)]
  simp only [col,y,mul_ite,mul_zero,sum_ite_eq',mem_days,le_refl,↓reduceIte,
    ← div_eq_mul_one_div,div_eq_iff hp.ne',one_mul,true_and]
  unfold L
  rw [lottery_entry hq le_rfl hi.le]
  have ht : (b:ℝ) - i ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hi)).ne'
  simp [ht,sub_eq_zero]

theorem dropout_strict (hb : 0 < b) {u : ℝ}
    (hq : Prob (fun _ => q)) (hu : Prob (fun _ => u)) (hqu : q < u)
    (hc : Critical b (loss (lottery b (fun _ => q) hq)) r)
    (hd : Critical b (loss (lottery b (fun _ => u) hu)) s)
    (low : limitRatio b * q < 1) : r < s := by
  have l := channel_law (lottery b (fun _ => u) hu) b
  have m := channel_law (lottery b (fun _ => q) hq) b
  by_cases hh : 1 ≤ limitRatio b * u
  · have hs := critical_unique l hb hd ((saturation hb hu).mpr hh)
    rw [hs]
    have hv := (threshold m hb hc (limit_ge b)).mp (limit_wins m)
    exact hv.lt_of_ne (by intro e; subst r; exact low.not_ge ((saturation hb hq).mp hc))
  have ht : Slower b (loss (lottery b (fun _ => q) hq))
      (loss (lottery b (fun _ => u) hu)) := by
    intro h hh i hi
    rw [lottery_loss hq hh hi,lottery_loss hu hh hi]
    exact mul_le_mul_of_nonneg_right hqu.le (sub_nonneg.mpr (Nat.cast_le.mpr hi))
  have hp := subcritical_active hb hu hd (lt_of_not_ge hh) (Nat.zero_le b)
  apply exposed_drop l m hb hd hc ht (Nat.zero_le b) le_rfl
    (price_tight l hb (Nat.zero_le _) hp) (price_end_pos hb _ _)
  rw [lottery_loss hq le_rfl (Nat.zero_le _),lottery_loss hu le_rfl (Nat.zero_le _),
    Nat.cast_zero,sub_zero]
  exact mul_lt_mul_of_pos_right hqu (Nat.cast_pos.mpr hb)

end Ski
