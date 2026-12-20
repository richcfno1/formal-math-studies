import Balance

namespace Triple

open Finset SimpleGraph
open scoped Classical
noncomputable section

def Split (n x y : ℕ) :=
  (x = n/2 ∧ y = n-n/2) ∨ (y = n/2 ∧ x = n-n/2)

variable {n x y : ℕ}

theorem Split.total (h : Split n x y) : x+y=n := by unfold Split at h; omega

theorem imbalance (j : x+y=n) (h : ¬ Split n x y) :
    (x:ℝ)*y < a n * b n := by
  unfold Split at h
  have p : x < n/2 ∨ y < n/2 := by omega
  unfold a b
  norm_cast
  rcases p with k | k
  · have t : n/2 < y := by omega
    have u : y=n-n/2+(n/2-x) := by omega
    nlinarith [Nat.sub_add_cancel k.le, Nat.sub_add_cancel (show n/2 ≤ n by omega)]
  have t : n/2 < x := by omega
  have u : x=n-n/2+(n/2-y) := by omega
  nlinarith [Nat.sub_add_cancel k.le, Nat.sub_add_cancel (show n/2 ≤ n by omega)]

theorem bridge (j : x+y=n) (p : 0 < x) (q : 0 < y) :
    ((x:ℝ)*y)*(price n * charge x y) = cap n := by
  have t : (x:ℝ)+y=n := by exact_mod_cast j
  have u : 0 < (n:ℝ) := by rw [←t]; positivity
  unfold price charge
  field_simp
  rw [add_comm, t]

theorem bridgeG (j : x+y=n) :
    ((x:ℝ)*y)*(g n x + g n y) = raw x y := by
  have t : (x:ℝ)+y=n := by exact_mod_cast j
  rw [g,g,show (n:ℝ)-x=y by linarith,show (n:ℝ)-y=x by linarith]
  rfl

theorem exactPrice (h : 4 ≤ n) (s : Split n x y) :
    g n x + g n y = price n * charge x y := by
  have t := s.total
  unfold Split at s
  have p : 0 < x := by omega
  have q : 0 < y := by omega
  apply mul_left_cancel₀ (show (x:ℝ)*y ≠ 0 by positivity)
  rw [bridge t p q,bridgeG t]
  rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  unfold raw cap a b
  unfold raw
  ring

theorem fullPrice (h : 4 ≤ n) (p : 0 < x) (q : 0 < y) (j : x+y=n) (s : ¬ Split n x y) :
    g n x + g n y < price n * charge x y := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (x:ℝ)*y by positivity)
  rw [bridge j p q,bridgeG j]
  obtain ⟨u,v,w⟩ := pieces h
  have t : (x:ℝ)+y=n := by exact_mod_cast j
  exact rawStrict (by exact_mod_cast p) (by exact_mod_cast q) u v
    (t.trans w.symm) (imbalance j s)

theorem edgePrice (h : 4 ≤ n) (p : 0 < x) (q : 0 < y) (j : x+y≤n) :
    g n x + g n y ≤ price n * charge x y := by
  have r : g n x + g n (n-x : ℕ) ≤ price n * charge x (n-x : ℕ) := by
    by_cases s : Split n x (n-x)
    · exact (exactPrice h s).le
    exact (fullPrice h p (by omega) (by omega) s).le
  have t : (y:ℝ) ≤ (n-x : ℕ) := by exact_mod_cast (show y ≤ n-x by omega)
  have a := gMono n (by exact_mod_cast q : (1:ℝ) ≤ y) t
  have b := one_div_le_one_div_of_le (by positivity : (0:ℝ) < y) t
  exact (add_le_add le_rfl a).trans (r.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl b) (pricePos h).le))

theorem equality (h : 4 ≤ n) (p : 0 < x) (q : 0 < y) (j : x+y≤n)
    (l : g n x + g n y = price n * charge x y) : Split n x y := by
  rcases j.eq_or_lt with t|t
  · by_contra s
    exact (fullPrice h p q t s).ne l
  have d : (y:ℝ) < (n-x : ℕ) := by exact_mod_cast (show y < n-x by omega)
  have r := edgePrice h p (show 0 < n-x by omega) (by omega)
  have a := gMono n (by exact_mod_cast q : (1:ℝ) ≤ y) d.le
  have b := one_div_lt_one_div_of_lt (by positivity : (0:ℝ) < y) d
  have c := mul_lt_mul_of_pos_left (add_lt_add_right b (1/(x:ℝ))) (pricePos h)
  unfold charge at l r
  linarith

end
end Triple
