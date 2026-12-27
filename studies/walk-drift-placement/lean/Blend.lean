import Passage

/-! Placements with fixed left-to-right relative odds. -/
noncomputable section
namespace Drift

def Layout (K N : ℕ) (x : Plan) := x 0 = 0 ∧ x (K+1) = N ∧
  ∀ i j, i < j → j ≤ K+1 → x i < x j

structure Field where
  base : ℝ
  ratio : Profile
  pos : 0 < base
  lo : ∀ i, 0 ≤ ratio i
  hi : ∀ i, ratio i ≤ 1

def Strict (D : Field) := ∀ i, 0 < D.ratio i ∧ D.ratio i < 1

variable (D : Field) (x : Plan)

def odds : ℕ → Profile
  | 0 => fun _ => D.base
  | i+1 => fun n => if n = x (i+1) then D.base * D.ratio (i+1) else odds i n

def pureTime := cost (fun _ => D.base)

def traverse (K N : ℕ) := expected (odds D x K) N 0

/-- The cost over each inter-marker span, combined by thinning the markers. -/
def blend (f : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,j => f 0 j
  | k+1,j => D.ratio (k+1) * blend f k j +
      (1-D.ratio (k+1)) * (blend f k (k+1) + f (k+1) j)

def lengthAt (i j : ℕ) := x j - x i

def total (K : ℕ) := blend D (fun i j => pureTime D (lengthAt x i j)) K (K+1)

variable {K N : ℕ} {x : Plan}

theorem layout_bound (hx : Layout K N x) {i : ℕ} (hi : i ≤ K+1) : x i ≤ N := by
  rw [← hx.2.1]
  rcases hi.eq_or_lt with rfl|hlt
  · exact le_rfl
  · exact (hx.2.2 _ _ hlt le_rfl).le

theorem length_bound (hx : Layout K N x) {i j : ℕ} (hj : j ≤ K+1) :
    lengthAt x i j ≤ N := (Nat.sub_le _ _).trans (layout_bound hx hj)

theorem odds_nn (x : Plan) (k n : ℕ) : 0 ≤ odds D x k n := by
  induction k with
  | zero => exact D.pos.le
  | succ k ih =>
    simp only [odds]
    split
    · exact mul_nonneg D.pos.le (D.lo _)
    · exact ih

theorem before_marker (x : Plan) (k t : ℕ) (h : t < x (k+1)) :
    increment (odds D x (k+1)) t = increment (odds D x k) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [increment,increment,ih (by omega)]
    simp only [odds,ite_eq_right h.ne]

theorem before_cost (x : Plan) (k t : ℕ) (h : t ≤ x (k+1)) :
    cost (odds D x (k+1)) t = cost (odds D x k) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cost,cost,ih (by omega),before_marker _ _ _ _ h]

theorem after_odds (hx : Layout K N x) (k t : ℕ) (hk : k ≤ K) (ht : x k < t) :
    odds D x k t = D.base := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [odds,ite_eq_right ht.ne']
    exact ih (by omega) ((hx.2.2 _ _ (Nat.lt_succ_self k) (by omega)).trans ht)

theorem mixed_increment (hx : Layout K N x) (k d : ℕ) (hk : k < K) :
    increment (odds D x (k+1)) (x (k+1)+d) =
      D.ratio (k+1) * increment (odds D x k) (x (k+1)+d) +
      (1-D.ratio (k+1)) * increment (fun _ => D.base) d := by
  have hs := hx.2.2 k (k+1) (by omega) (by omega)
  induction d with
  | zero =>
    obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (show x (k+1) ≠ 0 by omega)
    rw [Nat.add_zero,he,increment,increment,increment,
      after_odds D hx k (n+1) (by omega) (by omega),
      before_marker D x k n (by omega)]
    simp only [odds,ite_eq_left he.symm]
    ring
  | succ d ih =>
    rw [← Nat.add_assoc,increment,increment,increment,ih,
      after_odds D hx (k+1) _ (by omega) (by omega),
      after_odds D hx k _ (by omega) (by omega)]
    ring

theorem mixed_cost (hx : Layout K N x) (k d : ℕ) (hk : k < K) :
    cost (odds D x (k+1)) (x (k+1)+d) =
      D.ratio (k+1) * cost (odds D x k) (x (k+1)+d) +
      (1-D.ratio (k+1)) * (cost (odds D x k) (x (k+1)) + pureTime D d) := by
  induction d with
  | zero =>
    simp only [Nat.add_zero,before_cost D x k (x (k+1)) le_rfl,pureTime,cost]
    ring
  | succ d ih =>
    unfold pureTime at ih ⊢
    rw [← Nat.add_assoc,cost,cost,cost,ih,mixed_increment D hx k d hk]
    ring

theorem prefix_blend (hx : Layout K N x) {k j : ℕ} (hkj : k < j) (hj : j ≤ K+1) :
    cost (odds D x k) (x j) =
      blend D (fun s t => pureTime D (lengthAt x s t)) k j := by
  induction k generalizing j with
  | zero => simp [odds,blend,lengthAt,hx.1,pureTime]
  | succ k ih =>
    have h := hx.2.2 _ _ hkj hj
    have hh := mixed_cost D hx k (lengthAt x (k+1) j) (by omega)
    rw [show x (k+1) + lengthAt x (k+1) j = x j from Nat.add_sub_of_le h.le] at hh
    rw [hh,blend,ih (by omega) hj,ih (by omega) (by omega)]

theorem representation (hx : Layout K N x) : traverse D x K N = total D x K := by
  rw [traverse,expected_cost _ _ (odds_nn _ _ _),← hx.2.1,prefix_blend D hx (by omega) le_rfl]
  rfl

theorem blend_add (f g : ℕ → ℕ → ℝ) (k j : ℕ) :
    blend D (fun i t => f i t + g i t) k j = blend D f k j + blend D g k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [blend,blend,blend,ih,ih]
    ring

theorem blend_sub (f g : ℕ → ℕ → ℝ) (k j : ℕ) :
    blend D (fun i t => f i t - g i t) k j = blend D f k j - blend D g k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [blend,blend,blend,ih,ih]
    ring

theorem blend_nonneg {f : ℕ → ℕ → ℝ} {k j : ℕ} (hkj : k < j)
    (h : ∀ i t, i < t → t ≤ j → 0 ≤ f i t) : 0 ≤ blend D f k j := by
  induction k generalizing j with
  | zero => exact h _ _ hkj le_rfl
  | succ k ih =>
    rw [blend]
    exact add_nonneg (mul_nonneg (D.lo _) (ih (by omega) h))
      (mul_nonneg (sub_nonneg.mpr (D.hi _)) (add_nonneg
        (ih (Nat.lt_succ_self k) (fun i t hi ht => h i t hi (by omega))) (h _ _ hkj le_rfl)))

theorem blend_floor {f : ℕ → ℕ → ℝ} {k j : ℕ} (hkj : k < j)
    (h : ∀ i t, i < t → t ≤ j → 0 ≤ f i t) :
    (∏ i ∈ Finset.range k, D.ratio (i+1)) * f 0 j ≤ blend D f k j := by
  induction k generalizing j with
  | zero => simp [blend]
  | succ k ih =>
    rw [blend,Finset.prod_range_succ,mul_comm _ (D.ratio _),mul_assoc]
    apply le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (ih (by omega) h) (D.lo _))
    exact mul_nonneg (sub_nonneg.mpr (D.hi _)) (add_nonneg
      (blend_nonneg D (Nat.lt_succ_self k) (fun i t hi ht => h i t hi (by omega)))
      (h _ _ hkj le_rfl))

theorem blend_rigid (hs : Strict D) {f : ℕ → ℕ → ℝ} {k j : ℕ} (hkj : k < j)
    (h : ∀ i t, i < t → t ≤ j → 0 ≤ f i t) (he : blend D f k j = 0) :
    ∀ i t, i < t → (t ≤ k ∨ i ≤ k ∧ t = j) → f i t = 0 := by
  induction k generalizing j with
  | zero =>
    intro i t hi ht
    rwa [show i = 0 by omega,show t = j by omega]
  | succ k ih =>
    rw [blend] at he
    have hj := blend_nonneg D (by omega : k < j) h
    have h' (i t : ℕ) (hi : i < t) (ht : t ≤ k+1) := h i t hi (by omega)
    have hk := blend_nonneg D (Nat.lt_succ_self k) h'
    have h1 := h _ _ hkj le_rfl
    have h2 := mul_nonneg (D.lo (k+1)) hj
    have h3 := mul_nonneg (sub_nonneg.mpr (D.hi (k+1))) (add_nonneg hk h1)
    have e1 := (mul_eq_zero.mp (show D.ratio (k+1) * blend D f k j = 0 by linarith)).resolve_left
      (hs _).1.ne'
    have e2 := (mul_eq_zero.mp (show (1-D.ratio (k+1)) *
        (blend D f k (k+1) + f (k+1) j) = 0 by linarith)).resolve_left
      (sub_pos.mpr (hs _).2).ne'
    intro i t hi ht
    by_cases hh : t ≤ k+1
    · exact ih (Nat.lt_succ_self k) h' (by linarith) _ _ hi (by omega)
    by_cases hi' : i ≤ k
    · exact ih (by omega : k < j) h e1 _ _ hi (by omega)
    rw [show i = k+1 by omega,show t = j by omega]
    linarith only [e2,hk,h1]

end Drift
