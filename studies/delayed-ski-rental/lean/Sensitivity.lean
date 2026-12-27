import Rigidity
/-! Value stability and exact flat regions under a reduction of the loss
kernel. Both directions of the flatness test use a single old dual vector. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

def Slower (b : ℕ) (M L : ℕ → ℕ → ℝ) :=
  ∀ h ≤ b, ∀ i ≤ h, M h i ≤ L h i

theorem entry_mono (hl : Slower b M L) (hr : 0 ≤ r) (hh : h ≤ b) (i : ℕ) :
    entry b M r h i ≤ entry b L r h i := by
  rw [entry,entry]
  split
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (hl h hh i ‹_›) hr) _
  · exact le_rfl

theorem transfer_pack (ht : Slower b M L) (hr : 0 ≤ r) (hx : Pack b L r x) :
    Pack b M r x := by
  refine ⟨hx.pos, fun h hh => le_trans ?_ (hx.fits h hh)⟩
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (entry_mono ht hr hh i) (hx.pos i (mem_days.mp hi))

theorem transfer_cover (ht : Slower b M L) (hr : 0 ≤ r) (hy : Cover b M r y) :
    Cover b L r y := by
  refine ⟨hy.pos, fun i hi => le_trans (hy.covers i hi) ?_⟩
  exact sum_le_sum fun h hh => mul_le_mul_of_nonneg_right
    (entry_mono ht hr (mem_days.mp hh) i) (hy.pos h (mem_days.mp hh))

theorem value_mono (l : Law b L) (m : Law b M) (hb : 0 < b)
    (hr : Critical b L r) (hs : Critical b M s) (ht : Slower b M L) : s ≤ r := by
  obtain ⟨x,hx,hm⟩ := critical_wins l hb hr
  exact (threshold m hb hs hr.1).mp ⟨x,transfer_pack ht (zero_le_one.trans hr.1) hx,hm⟩

theorem column_congr (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (i : ℕ)
    (he : ∀ h ≤ b, x h = y h) : col b L r x i = col b L r y i :=
  sum_congr rfl fun h hh => by rw [he h (mem_days.mp hh)]

theorem flat_iff (l : Law b L) (m : Law b M) (hb : 0 < b)
    (hr : Critical b L r) (hs : Critical b M s) (ht : Slower b M L) :
    s = r ↔ Cover b M r (price b L r) := by
  have h0 := zero_le_one.trans hr.1
  constructor
  · intro he
    subst s
    have hy := price_cover m hb r
    have hh := transfer_cover ht h0 hy
    refine ⟨(price_cover l hb r).pos, fun i hi => ?_⟩
    rw [← column_congr b M r i (fun _ h => dual_unique l hb hr hh hs.2 h)]
    exact hy.covers i hi
  · intro hy
    refine (value_mono l m hb hr hs ht).eq_of_not_lt ?_
    intro hlt
    obtain ⟨x,hx,hm⟩ := critical_wins m hb hs
    have hx' : Pack b M r x := ⟨hx.pos, fun _ h => (row_strict m hlt hx hm h).le⟩
    have hu := (complementary hx' hy (hm.trans hr.2.symm)).2 _ le_rfl
      (price_end_pos hb L r)
    exact (row_strict m hlt hx hm le_rfl).ne hu

theorem strict_test (l : Law b L) (m : Law b M) (hb : 0 < b)
    (hr : Critical b L r) (hs : Critical b M s) (ht : Slower b M L) :
    s < r ↔ ∃ i ≤ b, col b M r (price b L r) i < 1 := by
  constructor
  · intro h
    by_contra! hu
    exact h.ne ((flat_iff l m hb hr hs ht).mpr ⟨(price_cover l hb r).pos,hu⟩)
  · rintro ⟨i,hi,h⟩
    exact (value_mono l m hb hr hs ht).lt_of_ne fun e =>
      h.not_ge (((flat_iff l m hb hr hs ht).mp e).covers i hi)

theorem exposed_drop (l : Law b L) (m : Law b M) (hb : 0 < b)
    (hr : Critical b L r) (hs : Critical b M s) (ht : Slower b M L)
    (hih : i ≤ h) (hh : h ≤ b) (hcol : col b L r (price b L r) i = 1)
    (hp : 0 < price b L r h) (hd : M h i < L h i) : s < r := by
  refine (strict_test l m hb hr hs ht).mpr ⟨i,hih.trans hh, ?_⟩
  rw [← hcol]
  have h₀ := zero_lt_one.trans_le hr.1
  refine sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_right
    (entry_mono ht h₀.le (mem_days.mp hj) i)
    ((price_cover l hb r).pos j (mem_days.mp hj))) ⟨h,mem_days.mpr hh,?_⟩
  rw [entry,entry,ite_eq_left hih,ite_eq_left hih]
  exact mul_lt_mul_of_pos_right (add_lt_add_right (mul_lt_mul_of_pos_left hd h₀) _) hp

/-- A one-sided perturbation bound, valid even for incomparable kernels. -/
theorem value_stability (l : Law b L) (m : Law b M) (hb : 0 < b)
    (hr : Critical b L r) (hs : Critical b M s) {ε : ℝ} (he : 0 ≤ ε)
    (hd : ∀ h ≤ b, ∀ i ≤ h, M h i - L h i ≤ ε) : s ≤ r * (1 + ε) := by
  let t := r * (1 + ε)
  have h₀ := zero_le_one.trans hr.1
  have hrt : r ≤ t := le_mul_of_one_le_right h₀ (le_add_of_nonneg_right he)
  obtain ⟨x,hx,hm⟩ := critical_wins l hb hr
  refine (threshold m hb hs (hr.1.trans hrt)).mp ⟨x,⟨hx.pos,fun h hh => ?_⟩,hm⟩
  have hu : row b M t x h - row b L r x h ≤
      ((t-r)*h + r * ε) * mass x (b+1) := by
    rw [row,row, ← sum_sub_distrib,mass,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sub_mul]
    apply mul_le_mul_of_nonneg_right _ (hx.pos i (mem_days.mp hi))
    have hv : entry b M r h i - entry b L r h i ≤ r * ε := by
      rw [entry,entry]
      split
      · linarith only [mul_le_mul_of_nonneg_left (hd h hh i ‹_›) h₀]
      · rw [sub_zero]
        exact mul_nonneg h₀ he
    linarith only [hv,step_ratio m hrt hh i]
  rw [hm,mul_one] at hu
  have hf := hx.fits h hh
  unfold rhs at *
  unfold t at *
  linarith only [hu,hf]

end Ski
