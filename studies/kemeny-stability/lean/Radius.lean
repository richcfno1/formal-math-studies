import Rigidity

/-!
Sharp uniform distance to a single tour. A row's distance to a point mass is
its probability of leaving the prescribed edge. The global condition in
`Worst` quantifies over every tour, including tours with zero weight.
-/
namespace Kemeny
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {f : V → V} {x q : ℝ} {n : ℕ}

/-- Uniform row total variation radius. -/
def radius (n : ℕ) (x : ℝ) : ℝ := n * x / (n - 1 + x)

def Worst (P : V → V → ℝ) : Prop :=
  ∀ f, Tour f → ∃ i, radius (Fintype.card V) (excess P) ≤ 1 - P i (f i)

theorem price_pos (hn : 2 ≤ n) (hx : x < 1) : 0 < price n x := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (by linarith) (sub_pos.mpr hx)

theorem radius_range (hn : 2 ≤ n) (hx0 : 0 ≤ x) (hx : x < 1) :
    0 ≤ radius n x ∧ radius n x < 1 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < n - 1 + x := by linarith
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hx0) hd.le, (div_lt_iff₀ hd).mpr ?_⟩
  have hp := price_pos hn hx
  unfold price at hp
  linarith

theorem error_iff (hn : 2 ≤ n) (hx0 : 0 ≤ x) {p : ℝ} (hp : 0 < p) :
    1 - p ≤ radius n x ↔ (1 - p) / p * price n x ≤ n * x := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < n - 1 + x := by linarith
  rw [radius, le_div_iff₀ hd, div_mul_eq_mul_div, div_le_iff₀ hp, price]
  constructor <;> intro he <;> linarith

theorem error_ge_iff (hn : 2 ≤ n) (hx0 : 0 ≤ x) {p : ℝ} (hp : 0 < p) :
    radius n x ≤ 1 - p ↔ n * x ≤ (1 - p) / p * price n x := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < n - 1 + x := by linarith
  rw [radius, div_le_iff₀ hd, div_mul_eq_mul_div, le_div_iff₀ hp, price]
  constructor <;> intro he <;> linarith

omit [DecidableEq V] in
theorem row_le_odds (hp : Law P) (f : V → V) (i : V) :
    (1 - P i (f i)) / P i (f i) ≤ odds P f :=
  single_le_sum (f := fun j => (1 - P j (f j)) / P j (f j))
    (fun j _ => div_nonneg (sub_nonneg.mpr (entry_le hp _ _)) (hp.1 j _)) (mem_univ i)

theorem simultaneous (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1)
    (hn : 2 ≤ Fintype.card V) :
    ∃ f ∈ supported P, odds P f ≤ Fintype.card V * excess P / price (Fintype.card V) (excess P) ∧
      ∀ i, 1 - P i (f i) ≤ radius (Fintype.card V) (excess P) := by
  obtain ⟨f,hf,ho⟩ := odds_stability hp hd hx
  have hb := price_pos hn hx
  refine ⟨f,hf,(le_div_iff₀ hb).mpr ho,fun i => ?_⟩
  rw [error_iff hn (excess_nonneg hp hd) (step_pos hp hf i)]
  exact le_trans (mul_le_mul_of_nonneg_right (row_le_odds hp _ _) hb.le) ho

theorem minimum_only (hp : Law P) (hd : 0 < oneMass P) (hx : excess P = 0)
    (hn : 2 ≤ Fintype.card V) : ∃ f, Tour f ∧ ∀ i, P i (f i) = 1 := by
  obtain ⟨f,hf,_,h⟩ := simultaneous hp hd (by rw [hx]; exact zero_lt_one) hn
  refine ⟨f,(mem_supported.mp hf).1, fun i => le_antisymm (entry_le hp _ _) ?_⟩
  have hi := h i
  rw [hx, radius, mul_zero, zero_div] at hi
  exact sub_nonpos.mp hi

theorem worst_tight (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1)
    (hn : 2 ≤ Fintype.card V) (hw : Worst P) : Tight P := by
  intro f hf
  obtain ⟨i,hi⟩ := hw f (mem_supported.mp hf).1
  rw [error_ge_iff hn (excess_nonneg hp hd) (step_pos hp hf i)] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (row_le_odds hp _ _) (price_pos hn hx).le)

theorem row_rigid (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1)
    (hn : 2 ≤ Fintype.card V) (hf : f ∈ supported P)
    (ho : odds P f * price (Fintype.card V) (excess P) ≤ Fintype.card V * excess P)
    (i : V) (hi : radius (Fintype.card V) (excess P) ≤ 1 - P i (f i)) :
    ∀ k, k ≠ i → P k (f k) = 1 := by
  rw [error_ge_iff hn (excess_nonneg hp hd) (step_pos hp hf i)] at hi
  have he := le_of_mul_le_mul_right (ho.trans hi) (price_pos hn hx)
  let a (k : V) := (1 - P k (f k)) / P k (f k)
  have ha (k : V) : 0 ≤ a k := div_nonneg (sub_nonneg.mpr (entry_le hp _ _)) (hp.1 k _)
  have hs : ∑ k ∈ univ.erase i, a k = 0 := by
    rw [sum_erase_eq_sub (mem_univ i)]
    exact sub_eq_zero.mpr (le_antisymm he (row_le_odds hp _ _))
  intro k hk
  have hz := (sum_eq_zero_iff_of_nonneg (fun k _ => ha k)).mp hs k
    (mem_erase.mpr ⟨hk, mem_univ _⟩)
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (step_pos hp hf k).ne')).symm

/-- The unique shape at the uniform error bound, valid even for three vertices. -/
theorem worst_form (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1)
    (hn : 2 ≤ Fintype.card V) (hw : Worst P) :
    ∃ f i, Tour f ∧ P = bypass f i (radius (Fintype.card V) (excess P)) := by
  obtain ⟨f,hf,ho⟩ := odds_stability hp hd hx
  have hft := (mem_supported.mp hf).1
  obtain ⟨i,hi⟩ := hw f hft
  have hdet := row_rigid hp hd hx hn hf ho i hi
  have hle := (error_iff hn (excess_nonneg hp hd) (step_pos hp hf i)).mpr
    ((mul_le_mul_of_nonneg_right (row_le_odds hp f i) (price_pos hn hx).le).trans ho)
  refine ⟨f,i,hft,?_⟩
  rw [le_antisymm hi hle]
  apply as_bypass hp hft hn i _ hdet
  rcases (excess_nonneg hp hd).eq_or_lt with hz | hpos
  · have h : P i (f i) = 1 := by
      rw [← hz, radius, mul_zero, zero_div] at hle
      exact le_antisymm (entry_le hp _ _) (sub_nonpos.mp hle)
    exact fun j hj => Or.inl (by
      by_contra hne
      exact hj.ne' (unit_row hp h (Ne.symm hne)))
  · exact tight_steps hp hd hx hpos (worst_tight hp hd hx hn hw) hf i

theorem radius_inverse (hn : 2 ≤ n) (hq : 0 ≤ q) (h1 : q < 1) :
    radius n ((n - 1 : ℝ) * q / (n - q)) = q := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - q := by linarith
  have hr : 0 ≤ (n - 1 : ℝ) * q / (n - q) :=
    div_nonneg (mul_nonneg (by linarith) hq) hd.le
  rw [radius, div_eq_iff (by linarith : (n : ℝ) - 1 + (n - 1 : ℝ) * q / (n - q) ≠ 0)]
  field_simp
  ring

theorem worst_iff (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1)
    (hn : 2 ≤ Fintype.card V) :
    Worst P ↔ ∃ f i q, Tour f ∧ 0 ≤ q ∧ q < 1 ∧ P = bypass f i q := by
  constructor
  · obtain ⟨hq,h1⟩ := radius_range hn (excess_nonneg hp hd) hx
    intro hw
    obtain ⟨f,i,hf,he⟩ := worst_form hp hd hx hn hw
    exact ⟨f,i,_,hf,hq,h1,he⟩
  · rintro ⟨f,i,q,hf,hq,h1,rfl⟩ g hg
    rw [bypass_excess hf i hn h1.le, radius_inverse hn hq h1]
    exact bypass_error hf i hn h1.le hg

end
end Kemeny
