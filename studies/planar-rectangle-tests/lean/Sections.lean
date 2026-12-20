import Price
import Margins
import Mathlib.Algebra.Polynomial.Roots

/-! Recovering weighted line sums from all strictly ordered line placements. -/

namespace RectTest
noncomputable section

def SameLine (L M : List (ℕ × ℕ)) : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    (a = b+c ∨ b = a+c ∨ c = a+b) → price L a b c = price M a b c

def sectionPoly (L : List (ℕ × ℕ)) (s w : ℕ → ℕ → ℕ) : Polynomial ℝ :=
  (L.map fun z => Polynomial.C (w z.1 z.2 : ℝ) * Polynomial.X ^ (s z.1 z.2)).sum

theorem section_coeff (L : List (ℕ × ℕ)) (s w : ℕ → ℕ → ℕ) (k : ℕ) :
    (sectionPoly L s w).coeff k =
    (mass L (fun i j => if s i j = k then w i j else 0) : ℝ) := by
  induction L with
  | nil => simp [sectionPoly, mass]
  | cons z L ih =>
    unfold sectionPoly mass at *
    simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, ih, Nat.cast_add,
      Polynomial.coeff_C_mul_X_pow, Nat.cast_ite, Nat.cast_zero]
    simp only [show k = s z.1 z.2 ↔ s z.1 z.2 = k from eq_comm]

theorem section_unique {p q : Polynomial ℝ}
    (he : ∀ t ∈ Set.Ioo (0 : ℝ) 1, p.eval ((2 : ℝ)^t) = q.eval ((2 : ℝ)^t)) :
    p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective
  apply ((Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).image hinj.injOn).mono
  rintro _ ⟨t,ht,rfl⟩
  exact he t ht

theorem section_row (L : List (ℕ × ℕ)) (x : ℝ) :
    (sectionPoly L (fun i _ => i) (fun _ j => 2^j)).eval x = value L x 2 := by
  induction L with
  | nil => simp [sectionPoly, value]
  | cons z L ih =>
    unfold sectionPoly value at *
    simp only [Nat.cast_pow, Nat.cast_ofNat] at ih
    simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_pow, Nat.cast_ofNat, ih]
    rw [mul_comm]

theorem section_col (L : List (ℕ × ℕ)) (x : ℝ) :
    (sectionPoly L (fun _ j => j) (fun i _ => 2^i)).eval x = value L 2 x := by
  induction L with
  | nil => simp [sectionPoly, value]
  | cons z L ih =>
    unfold sectionPoly value at *
    simp only [Nat.cast_pow, Nat.cast_ofNat] at ih
    simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_pow, Nat.cast_ofNat, ih]

theorem section_diag (L : List (ℕ × ℕ)) (N : ℕ) (hN : ∀ z ∈ L, z.2 ≤ N)
    (x : ℝ) (hx : x ≠ 0) :
    (sectionPoly L (fun i j => i+N-j) (fun _ j => 2^j)).eval x =
      x^N * value L x (2/x) := by
  induction L with
  | nil => simp [sectionPoly, value]
  | cons z L ih =>
    have hle := hN z (by simp)
    specialize ih (fun u hu => hN u (by simp [hu]))
    unfold sectionPoly value at *
    simp only [Nat.cast_pow, Nat.cast_ofNat] at ih
    simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_pow,
      Nat.cast_ofNat, ih, mul_add]
    congr 1
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hx),
      mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : z.2 ≤ z.1+N), pow_add]
    ring

theorem diag_coeff (L : List (ℕ × ℕ)) (N : ℕ) (hN : ∀ z ∈ L, z.2 ≤ N)
    (d : ℤ) (hd : 0 ≤ d + N) :
    (sectionPoly L (fun i j => i+N-j) (fun _ j => 2^j)).coeff (d+N).toNat =
    (mass L (fun i j => if (i : ℤ)-j = d then 2^j else 0) : ℝ) := by
  rw [section_coeff]
  unfold mass
  congr 2
  apply List.map_congr_left
  intro z hz
  have hn := hN _ hz
  simp only [show z.1+N-z.2 = (d+N).toNat ↔ (z.1 : ℤ)-z.2 = d by omega]

theorem lines_of_prices {L M : List (ℕ × ℕ)} (h : SameLine L M) : Lines L M := by
  have he (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
      (hl : a = b+c ∨ b = a+c ∨ c = a+b) (hs : (a+b+c)/2 = 1) :
      value L ((2 : ℝ)^a) ((2 : ℝ)^b) = value M ((2 : ℝ)^a) ((2 : ℝ)^b) := by
    simpa only [price, hs, div_one] using h a b c ha hb hc hl
  refine ⟨?_, ?_, ?_⟩
  · have e : sectionPoly L (fun i _ => i) (fun _ j => 2^j) =
        sectionPoly M (fun i _ => i) (fun _ j => 2^j) := by
      apply section_unique
      rintro t ⟨ht,hu⟩
      rw [section_row, section_row]
      simpa only [Real.rpow_one] using
        he t 1 (1-t) ht zero_lt_one (by linarith) (.inr (.inl (by ring))) (by ring)
    intro k
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff k) e
    simpa only [section_coeff, Nat.cast_inj] using hc
  · have e : sectionPoly L (fun _ j => j) (fun i _ => 2^i) =
        sectionPoly M (fun _ j => j) (fun i _ => 2^i) := by
      apply section_unique
      rintro t ⟨ht,hu⟩
      rw [section_col, section_col]
      simpa only [Real.rpow_one] using
        he 1 t (1-t) zero_lt_one ht (by linarith) (.inl (by ring)) (by ring)
    intro k
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff k) e
    simpa only [section_coeff, Nat.cast_inj] using hc
  · intro d
    let N := ((L ++ M).map Prod.snd).sum + d.natAbs
    have hh : ∀ z ∈ L ++ M, z.2 ≤ N := fun z hz =>
      (List.le_sum_of_mem (List.mem_map_of_mem (f := Prod.snd) hz)).trans (Nat.le_add_right _ _)
    have hl : ∀ z ∈ L, z.2 ≤ N := fun z hz => hh z (by simp [hz])
    have hm : ∀ z ∈ M, z.2 ≤ N := fun z hz => hh z (by simp [hz])
    have hd : 0 ≤ d + N := by unfold N; omega
    have e : sectionPoly L (fun i j => i+N-j) (fun _ j => 2^j) =
        sectionPoly M (fun i j => i+N-j) (fun _ j => 2^j) := by
      apply section_unique
      rintro t ⟨ht,hu⟩
      have hp : (2 : ℝ)^t ≠ 0 := by positivity
      rw [section_diag L N hl _ hp, section_diag M N hm _ hp]
      have he' := he t (1-t) 1 ht (by linarith) zero_lt_one (.inr (.inr (by ring))) (by ring)
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at he'
      rw [he']
    apply Nat.cast_injective (R := ℝ)
    rw [← diag_coeff L N hl d hd, ← diag_coeff M N hm d hd, e]

end
end RectTest
