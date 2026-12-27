import Channel
import Sensitivity
/-! Every extra day of constant delay strictly improves the optimum until
the break-even horizon. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

def fixedLag (d : ℕ) : Channel Unit where
  w := fun _ _ => 1
  lag := fun _ _ => d
  pos := fun _ _ => zero_le_one
  norm := by simp

theorem fixed_loss (d h i : ℕ) :
    loss (fixedLag d) h i = (h:ℝ) - min h (i+d) := by
  simp [loss,report,fixedLag]

theorem lag_order {d e : ℕ} (hde : d ≤ e) (b : ℕ) :
    Slower b (loss (fixedLag e)) (loss (fixedLag d)) := by
  intro h _ i _
  rw [fixed_loss,fixed_loss]
  exact sub_le_sub_left (Nat.cast_le.mpr (by omega)) _

theorem silent_limit {d : ℕ} (hd : b ≤ d) (hh : h ≤ b) (i : ℕ) :
    loss (fixedLag d) h i = 0 := by
  rw [fixed_loss, min_eq_left (by omega), sub_self]

theorem terminal_critical_iff (l : Law b L) (hb : 0 < b) :
    Critical b L (limitRatio b) ↔ ∀ i ≤ b, (b:ℝ) ≤ entry b L (limitRatio b) b i := by
  let y := fun h => if h = b then 1 / (b:ℝ) else 0
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have he (i : ℕ) : col b L (limitRatio b) y i = entry b L (limitRatio b) b i / b := by
    simp [col,y,div_eq_mul_inv]
  have hc : cost b (limitRatio b) y = 1 := by
    simp [cost,y,limit_rhs,mul_inv_cancel₀ hp.ne']
  constructor
  · intro hr i hi
    have hy := price_cover l hb (limitRatio b)
    have hz : ∀ h ≤ b, y h ≤ price b L (limitRatio b) h := by
      intro h hh
      unfold y
      split
      · subst h
        exact (price_end b L _).ge
      · exact hy.pos h hh
    have hv₀ := critical_gt hr
    have w (h : ℕ) : 0 < rhs (limitRatio b) h :=
      mul_pos (sub_pos.mpr hv₀) (by positivity)
    have hv₁ := (sum_eq_sum_iff_of_le (s := range (b+1))
      (fun h hh => mul_le_mul_of_nonneg_left (hz _ (mem_days.mp hh)) (w h).le)).mp
      (hc.trans hr.2.symm)
    have eq : ∀ h ≤ b, price b L (limitRatio b) h = y h :=
      fun _ h => mul_left_cancel₀ (w _).ne' (hv₁ _ (mem_days.mpr h)).symm
    have hv := hy.covers i hi
    rw [column_congr b L _ i eq, he, le_div_iff₀ hp, one_mul] at hv
    exact hv
  · intro hu
    have hy : Cover b L (limitRatio b) y := by
      refine ⟨fun h _ => ?_, fun i hi => ?_⟩
      · unfold y
        split <;> positivity
      · rw [he,le_div_iff₀ hp,one_mul]
        exact hu i hi
    have eq : ∀ h ≤ b, y h = round b L (limitRatio b) y h := by
      intro h hh
      refine (fixed_character l hb hh).mpr ⟨hy.pos h hh,hy.covers h hh,fun hpos => ?_⟩
      have e : h = b := by
        by_contra hn
        rw [show y h = 0 from ite_eq_right hn] at hpos
        exact lt_irrefl _ hpos
      subst h
      rw [he,diag l le_rfl,div_self hp.ne']
    refine ⟨limit_ge b,?_⟩
    rw [← hc]
    unfold score cost
    refine sum_congr rfl fun i hi => ?_
    rw [fixed_unique eq (mem_days.mp hi)]

theorem immediate (hb : 0 < b) :
    Critical b (loss (fixedLag 0)) (limitRatio b) := by
  apply (terminal_critical_iff (channel_law _ b) hb).mpr
  intro i hi
  rw [entry,ite_eq_left hi,fixed_loss,add_zero,min_eq_right hi]
  have ht : (i:ℝ) ≤ b := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_right (limit_ge b) (sub_nonneg.mpr ht)]

/-- A strict increase from column i to j on every surviving row, with
no positive intervening prices, forces coverage of i to fail. -/
theorem column_drop (l : Law b L) (hb : 0 < b) {j : ℕ} (hj : j ≤ b)
    (hp : 0 < price b L r j) (hz : ∀ k < j, i ≤ k → price b L r k = 0)
    (ht : ∀ k ≤ b, j ≤ k → entry b M r k i < entry b L r k j) :
    col b M r (price b L r) i < 1 := by
  rw [← price_tight l hb hj hp]
  refine sum_lt_sum ?_ ⟨b,mem_days.mpr le_rfl,
    mul_lt_mul_of_pos_right (ht b le_rfl hj) (price_end_pos hb L r)⟩
  intro k hk
  have hd := mem_days.mp hk
  by_cases hjk : j ≤ k
  · exact mul_le_mul_of_nonneg_right (ht k hd hjk).le ((price_cover l hb r).pos k hd)
  by_cases hik : i ≤ k
  · rw [hz k (lt_of_not_ge hjk) hik, mul_zero,mul_zero]
  · rw [entry,entry,ite_eq_right hik,ite_eq_right hjk]

theorem first_active (hb : 0 < b) (L : ℕ → ℕ → ℝ) (r : ℝ) (hi : i ≤ b) :
    ∃ j ≤ b, i ≤ j ∧ 0 < price b L r j ∧ ∀ k < j, i ≤ k → price b L r k ≤ 0 := by
  let S := (range (b+1)).filter (fun k => i ≤ k ∧ 0 < price b L r k)
  have hs : S.Nonempty := ⟨b,mem_filter.mpr ⟨mem_days.mpr le_rfl,hi,price_end_pos hb L r⟩⟩
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp (min'_mem S hs)
  refine ⟨_,mem_days.mp h₁,h₂,h₃,fun k hk hik => not_lt.mp fun h => ?_⟩
  exact hk.not_ge (min'_le S k (mem_filter.mpr
    ⟨mem_days.mpr (hk.le.trans (mem_days.mp h₁)),hik,h⟩))

theorem lag_strict (hb : 0 < b) {d e : ℕ} (hde : d < e) (hd : d < b)
    (hr : Critical b (loss (fixedLag d)) r) (hs : Critical b (loss (fixedLag e)) s) :
    s < r := by
  have l := channel_law (fixedLag d) b
  have m := channel_law (fixedLag e) b
  have ht := lag_order hde.le b
  let i := b - (d+1)
  have hi : i + (d+1) = b := Nat.sub_add_cancel hd
  have hib : i ≤ b := by omega
  obtain ⟨j,hj,hij,hp,hz⟩ := first_active hb (loss (fixedLag d)) r hib
  rcases hij.eq_or_lt with he | hlt
  · subst j
    apply exposed_drop l m hb hr hs ht hib le_rfl (price_tight l hb hib hp)
      (price_end_pos hb _ _)
    rw [fixed_loss,fixed_loss]
    exact sub_lt_sub_left (Nat.cast_lt.mpr (by omega)) _
  · apply (strict_test l m hb hr hs ht).mpr
    refine ⟨i,hib,column_drop l hb hj hp (fun k hk hki => le_antisymm (hz k hk hki)
      ((price_cover l hb r).pos k (hk.le.trans hj))) ?_⟩
    intro k hk hjk
    rw [entry,entry,ite_eq_left (hij.trans hjk),ite_eq_left hjk,fixed_loss,fixed_loss,
      min_eq_left (by omega : k ≤ i+e),min_eq_left (by omega : k ≤ j+d)]
    linarith only [(Nat.cast_lt (α := ℝ)).mpr hlt]

end Ski
