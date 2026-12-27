import Blend

/-! A lower curvature modulus and an integer-distance penalty for moving a cut. -/
noncomputable section
namespace Drift

def dist (a b : ℕ) := (a-b)+(b-a)

def Shift (a b u v : ℕ) :=
  (u = a ∧ v = b) ∨ (u = a+1 ∧ b = v+1 ∧ a < b) ∨ (a = u+1 ∧ v = b+1 ∧ b < a)

variable (D : Field)

def floorRate (N : ℕ) := (min D.base 1)^N

def penalty (N a b : ℕ) :=
  floorRate D N * (dist a b : ℝ) * ((dist a b : ℝ)-1)

def slope := increment (fun _ => D.base)

theorem slope_step (n : ℕ) : slope D (n+1) = slope D n + 2 * D.base^(n+1) := by
  unfold slope
  induction n with
  | zero => simp [increment]; ring
  | succ n ih =>
    rw [increment,ih,pow_succ _ (n+1)]
    have h := increment.eq_2 (fun _ => D.base) n
    linarith only [ih,h]

theorem step_time (n : ℕ) : pureTime D (n+1) = pureTime D n + slope D n := by
  rw [pureTime,cost]
  rfl

theorem rate_pos (N : ℕ) : 0 < floorRate D N :=
  pow_pos (lt_min D.pos zero_lt_one) _

theorem rate_le {m N : ℕ} (hm : m ≤ N) : floorRate D N ≤ D.base^m :=
  (pow_le_pow_of_le_one (le_min D.pos.le zero_le_one) (min_le_right _ _) hm).trans
    (pow_le_pow_left₀ (le_min D.pos.le zero_le_one) (min_le_left _ _) _)

theorem slope_bound {a b N : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    slope D a + 2 * floorRate D N * ((b : ℝ) - a) ≤ slope D b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [slope_step,Nat.cast_succ]
    linarith only [ih (by omega),rate_le D hb]

theorem penalty_nn (N a b : ℕ) : 0 ≤ penalty D N a b := by
  unfold penalty
  by_cases h : dist a b = 0
  · simp [h]
  · exact mul_nonneg (mul_nonneg (rate_pos D N).le (Nat.cast_nonneg _))
      (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ dist a b)))

theorem penalty_eq {N a b : ℕ} (h : penalty D N a b = 0) : dist a b ≤ 1 := by
  by_contra! hn
  have hh : (1 : ℝ) < dist a b := by exact_mod_cast hn
  exact (mul_pos (mul_pos (rate_pos D N) (zero_lt_one.trans hh)) (sub_pos.mpr hh)).ne' h

theorem penalty_down {N a b u v : ℕ} (h : Shift a b u v) :
    penalty D N a b - penalty D N a v =
      2 * floorRate D N * ((a : ℝ) - u) * ((a : ℝ) - v) := by
  unfold penalty dist
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl,hl⟩|⟨rfl,rfl,hl⟩
  · ring
  · rw [Nat.sub_eq_zero_of_le (by omega : a ≤ v+1), Nat.sub_eq_zero_of_le (by omega : a ≤ v)]
    simp only [Nat.cast_add,Nat.cast_sub (by omega : a ≤ v+1),
      Nat.cast_sub (by omega : a ≤ v),Nat.cast_one,Nat.cast_zero]
    ring
  · rw [Nat.sub_eq_zero_of_le (by omega : b ≤ u+1),Nat.sub_eq_zero_of_le (by omega : b+1 ≤ u+1)]
    simp only [Nat.cast_add,Nat.cast_sub (by omega : b ≤ u+1),
      Nat.cast_sub (by omega : b+1 ≤ u+1),Nat.cast_one,Nat.cast_zero]
    ring

theorem span_shift {N a b u v : ℕ} (h : Shift a b u v) (ha : a ≤ N) (hb : b ≤ N) :
    penalty D N a b - penalty D N a v ≤
      pureTime D a + pureTime D b - (pureTime D u + pureTime D v) := by
  rw [penalty_down D h]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl,hl⟩|⟨rfl,rfl,hl⟩
  · simp
  · rw [step_time D v,step_time D a,Nat.cast_succ]
    linarith only [slope_bound D (by omega : a ≤ v) (by omega : v ≤ N)]
  · rw [step_time D b,step_time D u,Nat.cast_succ,Nat.cast_succ]
    linarith only [slope_bound D (by omega : b ≤ u) (by omega : u ≤ N)]

def loss (K N : ℕ) (x y : Plan) :=
  blend D (fun i j => penalty D N (lengthAt x i j) (lengthAt y i j)) K (K+1)

theorem loss_self (K N : ℕ) (x : Plan) : loss D K N x x = 0 := by
  have h (k j : ℕ) :
      blend D (fun i t => penalty D N (lengthAt x i t) (lengthAt x i t)) k j = 0 := by
    induction k generalizing j with
    | zero => simp [blend,penalty,dist]
    | succ k ih => rw [blend,ih,ih]; simp [penalty,dist]
  exact h _ _

theorem loss_nonneg (K N : ℕ) (x y : Plan) : 0 ≤ loss D K N x y :=
  blend_nonneg D (Nat.lt_succ_self K) fun _ _ _ _ => penalty_nn _ _ _ _

theorem loss_rigid (hs : Strict D) {K N : ℕ} {x y : Plan}
    (he : loss D K N x y = 0) {i j : ℕ} (hij : i < j) (hj : j ≤ K+1) :
    dist (lengthAt x i j) (lengthAt y i j) ≤ 1 := by
  unfold loss at he
  exact penalty_eq D (blend_rigid D hs (Nat.lt_succ_self K)
    (fun _ _ _ _ => penalty_nn _ _ _ _) he i j hij (by omega))

def SpanShift (K : ℕ) (x y u v : Plan) := ∀ i j, i < j → j ≤ K+1 →
  Shift (lengthAt x i j) (lengthAt y i j) (lengthAt u i j) (lengthAt v i j)

theorem shift_total {K N : ℕ} {x y u v : Plan} (hx : Layout K N x) (hy : Layout K N y)
    (h : SpanShift K x y u v) :
    loss D K N x y - loss D K N x v ≤
      total D x K + total D y K - (total D u K + total D v K) := by
  unfold loss total
  apply sub_nonneg.mp
  rw [← blend_add,← blend_add,← blend_sub,← blend_sub,← blend_sub]
  apply blend_nonneg D (Nat.lt_succ_self K)
  exact fun i j hi hj => sub_nonneg.mpr
    (span_shift D (h i j hi hj) (length_bound hx hj) (length_bound hy hj))

theorem shift_weak {a b u v : ℕ} (h : Shift a b u v) :
    0 ≤ pureTime D a + pureTime D b - (pureTime D u + pureTime D v) := by
  apply le_trans _ (span_shift D h (le_max_left a b) (le_max_right a b))
  rw [penalty_down D h]
  have hh := mul_pos (by norm_num : (0:ℝ) < 2) (rate_pos D (max a b))
  rw [mul_assoc]
  apply mul_nonneg hh.le
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl,hl⟩|⟨rfl,rfl,hl⟩
  · simp
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast Nat.le_succ a))
      (sub_nonpos.mpr (by exact_mod_cast (by omega : a ≤ v)))
  · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.le_succ u))
      (sub_nonneg.mpr (by exact_mod_cast (by omega : b+1 ≤ u+1)))

theorem shift_floor {K : ℕ} {x y u v : Plan} (h : SpanShift K x y u v) :
    (∏ i ∈ Finset.range K, D.ratio (i+1)) *
        (pureTime D (lengthAt x 0 (K+1)) + pureTime D (lengthAt y 0 (K+1)) -
          (pureTime D (lengthAt u 0 (K+1)) + pureTime D (lengthAt v 0 (K+1)))) ≤
      total D x K + total D y K - (total D u K + total D v K) := by
  unfold total
  rw [← blend_add,← blend_add,← blend_sub]
  exact blend_floor D (Nat.lt_succ_self K) fun i j hi hj => shift_weak D (h i j hi hj)

theorem shift_rigid (hs : Strict D) {K : ℕ} {x y u v : Plan} (h : SpanShift K x y u v)
    (he : total D x K + total D y K ≤ total D u K + total D v K) {i j : ℕ} (hi : i < j)
    (hj : j ≤ K+1) (hm : lengthAt x i j ≠ lengthAt u i j) :
    dist (lengthAt x i j) (lengthAt y i j) ≤ 1 := by
  unfold total at he
  let f (i j : ℕ) := pureTime D (lengthAt x i j) + pureTime D (lengthAt y i j) -
    (pureTime D (lengthAt u i j) + pureTime D (lengthAt v i j))
  have hn (i j : ℕ) (hij : i < j) (ht : j ≤ K+1) : 0 ≤ f i j := shift_weak D (h i j hij ht)
  have hb : blend D f K (K+1) = 0 := by
    apply le_antisymm _ (blend_nonneg D (Nat.lt_succ_self K) hn)
    unfold f
    rw [blend_sub,blend_add,blend_add]
    exact sub_nonpos.mpr he
  have he' := blend_rigid D hs (Nat.lt_succ_self K) hn hb i j hi (by omega)
  have hx := h i j hi hj
  unfold f at he'
  generalize lengthAt x i j = a, lengthAt y i j = b,
    lengthAt u i j = c, lengthAt v i j = d at *
  have hb' := span_shift D hx (le_max_left a b) (le_max_right a b)
  rw [he',penalty_down D hx] at hb'
  by_contra! hh
  unfold dist at hh
  have hp := mul_pos (by norm_num : (0:ℝ) < 2) (rate_pos D (max a b))
  rw [mul_assoc] at hb'
  apply (not_lt.mpr hb') (mul_pos hp _)
  rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl,hl⟩|⟨rfl,rfl,hl⟩
  · contradiction
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (by exact_mod_cast Nat.lt_succ_self a))
      (sub_neg.mpr (by exact_mod_cast (by omega : a < d)))
  · exact mul_pos (sub_pos.mpr (by exact_mod_cast Nat.lt_succ_self c))
      (sub_pos.mpr (by exact_mod_cast (by omega : b+1 < c+1)))

end Drift
