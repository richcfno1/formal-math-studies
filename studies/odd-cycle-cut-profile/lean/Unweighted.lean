import Deletion
import Mathlib.Data.Fintype.BigOperators

/-!
# Ordinary finite graphs

Both the degree and the monochromatic edge count are cardinalities.
The latter counts the two orientations separately to keep every
comparison in the natural numbers.
-/

namespace OddCut

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {R : V → V → Prop} {N D : ℕ}

def uniform (N : ℕ) (_ : V) : ℝ := 1 / (N : ℝ)
def adj (R : V → V → Prop) (x y : V) : ℝ := bit (R x y)
def degree (R : V → V → Prop) (x : V) : ℕ := (univ.filter (R x)).card
def directed (R : V → V → Prop) (b : V → Bool) : ℕ :=
  (univ.filter fun xy : V × V => R xy.1 xy.2 ∧ b xy.1 = b xy.2).card

theorem uniform_prob (hn : 0 < N) (he : Fintype.card V = N) :
    Prob (uniform (V := V) N) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  refine ⟨fun _ => div_pos one_pos hp,?_⟩
  simp [uniform,he,nsmul_eq_mul,hp.ne']

theorem degree_scale (R : V → V → Prop) (x : V) (N : ℕ) :
    avg (uniform N) (adj R x) = degree R x / (N : ℝ) := by
  unfold avg uniform degree
  rw [← mul_sum,card_filter]
  simp [adj,bit]
  ring

theorem loss_scale (R : V → V → Prop) (b : V → Bool) (N : ℕ) :
    loss (uniform N) (adj R) b = directed R b / (2*(N:ℝ)^2) := by
  have hm (x y : V) : mono (adj R) b x y =
      if R x y ∧ b x = b y then 1 else 0 := by
    by_cases h : b x = b y <;> simp [mono,adj,bit,h]
  unfold loss avg uniform directed
  rw [card_filter,← univ_product_univ,sum_product]
  simp only [← mul_sum,hm,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  ring

omit [Fintype V] in
theorem adj_supp (R : V → V → Prop) : supp (adj R) = R := by
  funext x y
  by_cases h : R x y <;> simp [supp,adj,bit,h]

theorem simple_model (h : Free R) (hb : ¬ Bip R)
    (hn : 0 < N) (he : Fintype.card V = N) (hd : ∀ x, D ≤ degree R x) :
    Dense (uniform N) (adj R) (D/(N:ℝ)) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  refine ⟨uniform_prob hn he,⟨?_,fun _ _ => bit_nonneg _,fun _ _ => bit_le _⟩,
    by rwa [adj_supp],by rwa [adj_supp],?_⟩
  · intro x y
    exact congrArg bit (propext ⟨h.1 x y,h.1 y x⟩)
  · intro x
    rw [degree_scale]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hd x) hp.le

theorem degree_fraction (hn : 0 < N) (ht : 3*N < 8*D) :
    (3:ℝ) < 8*(D/(N:ℝ)) := by
  rw [← mul_div_assoc,lt_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < N)]
  exact_mod_cast ht

theorem distance_scale (hn : 0 < N) (ht : 3*N < 8*D) (R : V → V → Prop) (b : V → Bool) :
    (3*(D/(N:ℝ))-1)^2 ≤ loss (uniform N) (adj R) b ↔
      2*(3*D-N)^2 ≤ directed R b := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  rw [loss_scale,le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hp))]
  have eq : (3*(D/(N:ℝ))-1)^2 * (2*(N:ℝ)^2) = 2*((↑(3*D-N:ℕ)):ℝ)^2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [show 3*(D/(N:ℝ))-1 = (3*D-N)/(N:ℝ) by
      rw [sub_div,div_self hp.ne',mul_div_assoc]]
    rw [div_pow]
    calc
      _ = 2 * (((3*(D:ℝ)-N)^2 / N^2) * N^2) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (sq_pos_of_pos hp).ne']
  rw [eq]
  exact_mod_cast Iff.rfl

theorem simple_bounds (h : Free R) (hb : ¬ Bip R) (hn : 0 < N)
    (he : Fintype.card V = N) (hd : ∀ x, D ≤ degree R x) (ht : 3*N < 8*D) :
    5*D ≤ 2*N ∧ (∀ b, 2*(3*D-N)^2 ≤ directed R b) ∧
      ∃ b, 25*directed R b ≤ 2*N^2 := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  obtain ⟨hu,hl,hr⟩ := distance_bounds (simple_model h hb hn he hd) (degree_fraction hn ht)
  obtain ⟨b,hb'⟩ := distance_attained (uniform N) (adj R)
  rw [← mul_div_assoc,div_le_iff₀ hp] at hu
  refine ⟨by exact_mod_cast hu,fun c =>
    (distance_scale hn ht R c).mp (hl.trans (distance_le _ _ _)),b,?_⟩
  rw [← hb',loss_scale,div_le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hp))
    (by norm_num),one_mul,mul_comm] at hr
  exact_mod_cast hr

end
end OddCut
