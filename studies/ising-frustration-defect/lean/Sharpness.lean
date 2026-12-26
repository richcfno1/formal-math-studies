import Circuit

open Finset
open scoped Classical
noncomputable section
namespace Frustration
variable {E G : Type*} [AddGroup G]
variable {c : E → Spin G} {a : Spin G} {S B D : Finset E} {t u : E → ℝ} {e : ℝ}

variable {s : E → ℝ} {x : ℝ}

def Frustrated (S : Finset E) (s : E → ℝ) :=
  (∀ i ∈ S, |s i| = 1) ∧ (∏ i ∈ S, s i) = -1

def reversedAt (p : E) (i : E) : ℝ := if p = i then -1 else 1

theorem one_reversal {p : E} (hp : p ∈ S) : Frustrated S (reversedAt p) := by
  constructor
  · intro i _
    unfold reversedAt
    split <;> simp
  · unfold reversedAt
    rw [prod_ite_eq, ite_eq_left hp]

theorem frustrated_distance (h : Circuit c S) (hf : Frustrated S s)
    (hx : 0 ≤ x) (y : G) :
    ∃ i ∈ S, |x * c i y - x * s i| = 2 * x := by
  have hm : ¬ ∀ i ∈ S, c i y = s i := by
    intro hall
    have ht : (1 : ℝ) = -1 := (show (∏ i ∈ S, c i y) = 1 from h.2.1 y).symm.trans
      ((prod_congr rfl hall).trans hf.2)
    norm_num at ht
  obtain ⟨i, hi⟩ := not_forall.mp hm
  obtain ⟨hI, hn⟩ := not_forall.mp hi
  have H : (c i y - s i) * (c i y + s i) = 0 := by
    nlinarith [(c i).self y, signed_square (hf.1 i hI)]
  have he := (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hn)
  refine ⟨i, hI, ?_⟩
  rw [show x * c i y - x * s i = -(2 * x) * s i by rw [show c i y = -s i by linarith]; ring,
    abs_mul, abs_neg, hf.1 i hI, mul_one, abs_of_nonneg (by positivity)]

theorem erase_sign (hf : Frustrated S s) {i : E} (hi : i ∈ S) :
    (∏ j ∈ S.erase i, s j) = -s i := by
  calc
    _ = (∏ j ∈ S.erase i, s j) * s i * s i := by
      rw [mul_assoc, signed_square (hf.1 i hi), mul_one]
    _ = -s i := by rw [prod_erase_mul _ _ hi, hf.2, neg_one_mul]

theorem circuit_loss [Fintype G] (h : Circuit c S) (hf : Frustrated S s)
    (hx : 0 ≤ x) (hx' : x < 1) {i : E} (hi : i ∈ S) :
    loss c (c i) S (fun _ => x) (fun j => x * s j) =
    2 * x ^ (S.card - 1) * (1 - x ^ 2) / (1 - (x ^ S.card) ^ 2) := by
  have hn := h.1
  have hp := pow_lt_one₀ hx hx' (show S.card ≠ 0 by omega)
  have hl := pow_le_pow_of_le_one hx hx'.le (show 1 ≤ S.card - 1 by omega)
  rw [pow_one] at hl
  have he : x ^ S.card = x ^ (S.card - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [loss, circuit_formula h hi, circuit_formula h hi, prod_mul_distrib, prod_mul_distrib,
    erase_sign hf hi, hf.2]
  simp only [prod_const, card_erase_of_mem hi]
  rw [show x * s i + x ^ (S.card - 1) * -s i = (x - x ^ (S.card - 1)) * s i by ring,
    show 1 + x ^ S.card * -1 = 1 - x ^ S.card by ring, abs_div, abs_mul,
    hf.1 i hi, mul_one, abs_of_nonneg (sub_nonneg.mpr hl), abs_of_pos (sub_pos.mpr hp)]
  have h1 : 0 < 1 + x ^ S.card := by positivity
  have h2 : 0 < 1 - x ^ S.card := by linarith
  rw [show 1 - (x ^ S.card) ^ 2 = (1 + x ^ S.card) * (1 - x ^ S.card) by ring,
    div_sub_div _ _ h1.ne' h2.ne']
  congr 1
  rw [he]
  ring


theorem model_sharp [Fintype E] {p : E} (hp : p ∈ S) (hn : 2 ≤ S.card)
    (hx : 0 < x) (hx' : x < 1) :
    Visible (star S p) S ∧
    Window S (fun _ => x) (fun i => x * reversedAt p i) ∧
    (∀ i ∈ S, loss (star S p) (star S p i) S (fun _ => x)
      (fun j => x * reversedAt p j) ≤ 2 * x ^ (S.card - 1)) ∧
    ∀ y, ∃ i ∈ S, |x * star S p i y - x * reversedAt p i| = 2 * x := by
  have hc := star_circuit hp hn
  have hf := one_reversal hp
  refine ⟨circuit_visible hc, ?_, ?_, frustrated_distance hc hf hx.le⟩
  · intro i hi
    rw [abs_mul, hf.1 i hi, mul_one, abs_of_pos hx]
    exact ⟨le_rfl, hx'⟩
  · intro i hi
    rw [circuit_loss hc hf hx.le hx' hi]
    have hu := pow_lt_one₀ hx.le hx' (show S.card ≠ 0 by omega)
    have hl := pow_le_pow_of_le_one hx.le hx'.le (show 1 ≤ S.card by omega)
    rw [pow_one] at hl
    have hq : 0 ≤ x ^ S.card := by positivity
    rw [div_le_iff₀ (by nlinarith : 0 < 1 - (x ^ S.card) ^ 2)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem exponent_obstruction [Fintype E] {p : E} (hp : p ∈ S) (hn : 2 ≤ S.card)
    {k : ℕ} (hk : k < S.card - 1) {C : ℝ} (hC : 0 < C) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧
      ∀ y, ∃ i ∈ S, ∀ j ∈ S, C * loss (star S p) (star S p j) S (fun _ => x)
        (fun l => x * reversedAt p l) < |x * star S p i y - x * reversedAt p i| ^ k := by
  let x := 1 / (2 * C + 2)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := by unfold x; rw [div_lt_iff₀ (by positivity)]; linarith
  have hc : 2 * C * x < 1 := by
    unfold x
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨_, _, hL, hd⟩ := model_sharp hp hn hx hx'
  refine ⟨x, hx, hx', fun y => ?_⟩
  obtain ⟨i, hi, he⟩ := hd y
  refine ⟨i, hi, fun j hj => ?_⟩
  rw [he]
  calc
    _ ≤ C * (2 * x ^ (S.card - 1)) := mul_le_mul_of_nonneg_left (hL j hj) hC.le
    _ ≤ C * (2 * x ^ (k + 1)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hx.le hx'.le hk) (by norm_num)) hC.le
    _ = (2 * C * x) * x ^ k := by rw [pow_succ]; ring
    _ < x ^ k := mul_lt_of_lt_one_left (by positivity) hc
    _ ≤ (2 * x) ^ k := pow_le_pow_left₀ hx.le (by linarith) _

end Frustration
