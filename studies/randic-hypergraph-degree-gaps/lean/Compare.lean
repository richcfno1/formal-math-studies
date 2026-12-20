import Clique

namespace Randic

open Finset
noncomputable section

variable {E : Graph} {e : Edge} {k n r m d : ℕ}

def scale (k d : ℕ) := Real.sqrt ((d : ℝ) ^ (k-2))

theorem splitPower (hk : 2 ≤ k) (d : ℕ) :
    Real.sqrt ((d : ℝ)^k) = d * scale k d := by
  have j : (d : ℝ)^k = (d : ℝ)^2 * (d : ℝ)^(k-2) := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [j,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),scale]

theorem scaleBig (w : Window k n r) : 2 ≤ scale k (D k n) := by
  have p := w.rank
  have q := w.order
  have u := w.bigD
  have v : D k n ≤ (D k n)^(k-2) := by
    simpa using Nat.pow_le_pow_right (show D k n > 0 by omega) (show 1 ≤ k-2 by omega)
  apply (Real.le_sqrt (by norm_num) (by positivity : (0:ℝ) ≤ (D k n : ℝ)^(k-2))).mpr
  exact_mod_cast (show 2^2 ≤ (D k n)^(k-2) by omega)

theorem edgeBound (h : e ∈ E) (p : e.card = k) (hk : 2 ≤ k)
    (g : ∀ v ∈ vertices E, deg E v ≤ d) :
    phi (product E e) ≤ 1 + d * scale k (d+1) := by
  have a : product E e ≤ d ^ k := by
    rw [← p]
    exact prod_le_pow_card _ _ _ (fun v t => g v (inside h t))
  have b : 1 ≤ Real.sqrt (product E e) := Real.one_le_sqrt.mpr (by exact_mod_cast good h)
  have c : scale k d ≤ scale k (d+1) := Real.sqrt_le_sqrt
    (by exact_mod_cast Nat.pow_le_pow_left (show d ≤ d+1 by omega) (k-2))
  unfold phi
  apply add_le_add
  · simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) b
  calc
    _ ≤ Real.sqrt ((d:ℝ)^k) := Real.sqrt_le_sqrt (by exact_mod_cast a)
    _ = d * scale k d := splitPower hk d
    _ ≤ _ := mul_le_mul_of_nonneg_left c (by positivity)

theorem lowBound (h : Has k m E) (hk : 2 ≤ k)
    (g : ∀ v ∈ vertices E, deg E v ≤ d) :
    score E ≤ m * (1 + d * scale k (d+1)) := by
  have b := sum_le_card_nsmul E (fun e => phi (product E e))
    (1 + d * scale k (d+1)) (fun e a => edgeBound a (h.2 e a) hk g)
  simpa only [h.1,score,nsmul_eq_mul] using b

theorem separate (c r d z : ℝ) (hc : 0 ≤ c) (hr : 0 < r) (h : 2*r*d ≤ c) (hz : 2 ≤ z) :
    (c+r)*(1+(d-1)*z) < c*(d*z) := by
  have p : 0 ≤ c-r*d+r := by linarith
  have u := mul_nonneg p (sub_nonneg.mpr hz)
  linarith

theorem forces (w : Window k n r) (h : Maximum k (count k n r) E) :
    ∃ x ∈ vertices E, D k n ≤ deg E x := by
  obtain ⟨F,a,s⟩ := competitor w
  have hk := w.rank
  have u := (lower s (by omega)).trans (h.2 F a)
  rw [splitPower (by omega : 2 ≤ k)] at u
  have p : (0:ℝ) < r := by exact_mod_cast w.extra
  have q : (2:ℝ)*r*D k n ≤ n.choose k := by exact_mod_cast w.comparison
  have j := separate _ _ _ _ (by positivity) p q (scaleBig w)
  by_contra g
  have t : ∀ v ∈ vertices E, deg E v ≤ D k n - 1 := by
    intro v hv
    have b : ¬ D k n ≤ deg E v := fun c => g ⟨v,hv,c⟩
    omega
  have z := u.trans (lowBound h.1 (by omega) t)
  have v := w.bigD
  rw [Nat.sub_add_cancel (by omega : 1 ≤ D k n), Nat.cast_sub (by omega : 1 ≤ D k n),
    count, Nat.cast_add,Nat.cast_one] at z
  exact j.not_ge z

end
end Randic
