import Rigidity

/-! Attaining the complete chain bound for every number of drifts. -/
noncomputable section
namespace Drift
open Finset

def medium (b : ℕ) : Field where
  base := 1
  ratio _ := (b : ℝ)/(b+1)
  pos := zero_lt_one
  lo _ := div_nonneg (Nat.cast_nonneg _) (by positivity)
  hi _ := (div_le_one (by positivity)).mpr (by linarith)

variable (b K : ℕ)

theorem strict_medium (hb : 0 < b) : Strict (medium b) := by
  intro i
  have h : (0:ℝ) < b := by exact_mod_cast hb
  exact ⟨div_pos h (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem square_time (n : ℕ) : pureTime (medium b) n = (n : ℝ)^2 := by
  have h (k : ℕ) : slope (medium b) k = 2*(k : ℝ)+1 := by
    induction k with
    | zero => simp [slope,increment]
    | succ k ih => rw [slope_step,ih]; simp [medium]; ring
  induction n with
  | zero => simp [pureTime,cost]
  | succ n ih => rw [step_time,ih,h,Nat.cast_succ]; ring

def anchor (i : ℕ) : ℕ := if i = 0 then 0 else if i = K+1 then i+2*b else i+b

theorem anchor_layout : Layout K (K+1+2*b) (anchor b K) := by
  refine ⟨by simp [anchor],by simp [anchor],?_⟩
  intro i j hi hj
  unfold anchor
  split_ifs <;> omega

def avgLast (x : Plan) : ℕ → ℝ
  | 0 => 0
  | k+1 => (b * avgLast x k + x (k+1)) / (b+1)

theorem moment (x : Plan) (hx : x 0 = 0) (k j : ℕ) (hk : k ≤ K) (hj : k < j) (ht : j ≤ K+1) :
    blend (medium b) (fun s t => ((anchor b K t : ℝ)-anchor b K s) *
      ((x t : ℝ)-x s)) k j =
      ((anchor b K j : ℝ)-k) * x j - ((anchor b K j : ℝ)-k-(2*b+1)) * avgLast b x k := by
  induction k generalizing j with
  | zero => simp [blend,avgLast,anchor,hx]
  | succ k ih =>
    rw [blend,ih j (by omega) (by omega) ht,ih (k+1) (by omega) (by omega) (by omega)]
    rw [show anchor b K (k+1) = k+1+b by simp [anchor,show k ≠ K by omega],avgLast]
    simp only [medium,Nat.cast_add,Nat.cast_one]
    have h : (0:ℝ) < b+1 := by positivity
    field_simp
    ring

theorem product_moment {x : Plan} {N : ℕ} (hx : Layout K N x) :
    blend (medium b) (fun i j => (lengthAt (anchor b K) i j : ℝ) * lengthAt x i j)
      K (K+1) = (2*b+1) * (N : ℝ) := by
  have he := moment b K x hx.1 K (K+1) le_rfl (by omega) le_rfl
  rw [(anchor_layout b K).2.1,hx.2.1] at he
  push_cast at he
  apply Eq.trans _ (he.trans (by ring))
  apply blend_congr _ (Nat.lt_succ_self K)
  intro i j hi hj
  rw [lengthAt,lengthAt,Nat.cast_sub ((anchor_layout b K).2.2 i j hi hj).le,
    Nat.cast_sub (hx.2.2 i j hi hj).le]

theorem sum_moment {x : Plan} {N : ℕ} (hx : Layout K N x) :
    blend (medium b) (fun i j => (lengthAt x i j : ℝ)) K (K+1) = N := by
  have h (k j : ℕ) (hk : k < j) (hj : j ≤ K+1) :
      blend (medium b) (fun i j => (lengthAt x i j : ℝ)) k j = x j := by
    induction k generalizing j with
    | zero => simp [blend,lengthAt,hx.1]
    | succ k ih =>
      rw [blend,ih _ (by omega) hj,ih _ (by omega) (by omega),lengthAt,
        Nat.cast_sub (hx.2.2 _ _ hk hj).le]
      ring
  exact (h K (K+1) (by omega) le_rfl).trans (by rw [hx.2.1])

def shifted (t r i : ℕ) := t*anchor b K i + if r < i then 1 else 0

theorem shifted_layout (t r : ℕ) (ht : 0 < t) (hr : r ≤ K) :
    Layout K (t*(K+1+2*b)+1) (shifted b K t r) := by
  refine ⟨by simp [shifted,anchor],by simp [shifted,anchor,show r < K+1 by omega],?_⟩
  intro i j hi hj
  have h := Nat.mul_lt_mul_of_pos_left ((anchor_layout b K).2.2 i j hi hj) ht
  unfold shifted
  split_ifs <;> omega

def error (t : ℕ) (x : Plan) (i j : ℕ) :=
  let d := (lengthAt x i j : ℝ) - t * (lengthAt (anchor b K) i j : ℝ)
  d * (d-1)

def supportLine (t N : ℕ) :=
  (2*t*(2*b+1)+1 : ℝ)*N - ((t:ℝ)^2*(2*b+1)+t) * (K+1+2*b)

theorem linear_blend (D : Field) (a : ℝ) (f : ℕ → ℕ → ℝ) (k j : ℕ) :
    blend D (fun i l => a*f i l) k j = a * blend D f k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [blend,blend,ih,ih]; ring

theorem residual {N : ℕ} {x : Plan} (t : ℕ) (hx : Layout K N x) :
    traverse (medium b) x K N = supportLine b K t N +
      blend (medium b) (error b K t x) K (K+1) := by
  let a (i j : ℕ) := (lengthAt (anchor b K) i j : ℝ)
  let y (i j : ℕ) := (lengthAt x i j : ℝ)
  have e : error b K t x = fun i j =>
      (pureTime (medium b) (lengthAt x i j) - 2*t*(a i j*y i j) - y i j) +
        ((t:ℝ)^2 * (a i j*a i j) + t*a i j) := by
    funext i j
    rw [square_time]
    unfold error a y
    ring
  rw [representation _ hx,total,e,blend_add,blend_sub,blend_sub,blend_add,
    linear_blend _ (2*t : ℝ),linear_blend _ ((t:ℝ)^2),linear_blend _ (t:ℝ)]
  unfold a y
  rw [product_moment _ _ hx,sum_moment _ _ hx,product_moment _ _ (anchor_layout _ _),
    sum_moment _ _ (anchor_layout _ _)]
  unfold supportLine
  push_cast
  ring

theorem universal_line {N : ℕ} {x : Plan} (t : ℕ) (hx : Layout K N x) :
    supportLine b K t N ≤ traverse (medium b) x K N := by
  rw [residual b K t hx]
  apply le_add_of_nonneg_right
  apply blend_nonneg _ (Nat.lt_succ_self K)
  intro i j _ _
  unfold error
  by_cases h : lengthAt x i j ≤ t * lengthAt (anchor b K) i j
  · have hh : (lengthAt x i j : ℝ) ≤ t * lengthAt (anchor b K) i j := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) (by linarith)
  · have hh : (t : ℝ) * lengthAt (anchor b K) i j + 1 ≤ lengthAt x i j := by
      exact_mod_cast (by omega : t * lengthAt (anchor b K) i j + 1 ≤ lengthAt x i j)
    exact mul_nonneg (by linarith) (by linarith)

theorem shifted_value (t r : ℕ) (ht : 0 < t) (hr : r ≤ K) :
    traverse (medium b) (shifted b K t r) K (t*(K+1+2*b)+1) =
      supportLine b K t (t*(K+1+2*b)+1) := by
  have hs := shifted_layout b K t r ht hr
  rw [residual b K t hs]
  suffices blend (medium b) (error b K t (shifted b K t r)) K (K+1) = 0 by rw [this,add_zero]
  have hz (k j : ℕ) : blend (medium b) (fun _ _ => 0) k j = 0 := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih => rw [blend,ih,ih]; ring
  rw [← hz K (K+1)]
  apply blend_congr _ (Nat.lt_succ_self K)
  intro i j hi hj
  unfold error lengthAt
  rw [Nat.cast_sub (hs.2.2 _ _ hi hj).le,Nat.cast_sub ((anchor_layout b K).2.2 _ _ hi hj).le]
  unfold shifted
  by_cases h : r < i
  · simp [h,h.trans hi,-mul_eq_zero]
    ring
  by_cases h' : r < j <;> simp [h,h',-mul_eq_zero] <;> ring

theorem shifted_best (t r : ℕ) (ht : 0 < t) (hr : r ≤ K) :
    Best (medium b) K (t*(K+1+2*b)+1) (shifted b K t r) := by
  refine ⟨shifted_layout b K t r ht hr,?_⟩
  intro y hy
  rw [shifted_value b K t r ht hr]
  exact universal_line b K t hy

theorem count_sharp (hb : 0 < b) (t : ℕ) (ht : 0 < t) :
    (optima (medium b) K (t*(K+1+2*b)+1)).card = K+1 := by
  apply le_antisymm (count_optima _ (strict_medium b hb) _ _)
  let f (r : ℕ) := encode (shifted_layout b K t (min r K) ht (min_le_right r K))
  apply le_trans (card_range (K+1)).symm.le
  apply card_le_card_of_injOn f
  · intro r _
    have hx := shifted_best b K t (min r K) ht (min_le_right r K)
    apply (mem_optima _).mpr
    refine ⟨encoded_layout hx.1,fun y hy => ?_⟩
    rw [representation _ (encoded_layout hx.1),encoded_total _ hx.1,representation _ hy]
    exact best_total _ hx hy
  · intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hh (s : ℕ) (hs : s ≤ K+1) :
        shifted b K t i s = shifted b K t j s := by
      have he' := congrArg (fun c => readCode c s) he
      unfold f at he'
      simpa only [encoded _ hs,min_eq_left (by omega : i ≤ K),min_eq_left (by omega : j ≤ K)]
        using he'
    rcases lt_trichotomy i j with h|h|h
    · have := hh j (by omega)
      simp [shifted,h] at this
    · exact h
    · have := hh i (by omega)
      simp [shifted,h] at this

end Drift
