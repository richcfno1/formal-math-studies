import Thresholds

/-! Finite layer decomposition for arbitrary monotone functions of the
depth. No assumptions on independence or equality of letter frequencies. -/
namespace Water
open Finset
noncomputable section
variable {n N m : ℕ} {w : Weight (N+1) m}

def transform (w : Weight n m) (u : ℕ → ℝ) :=
  atCol fun i => ∑ f, w f * u (depth f i)

def inc (u : ℕ → ℝ) (j : ℕ) := u (j+1) - u j

theorem layers (u : ℕ → ℝ) (v : ℝ) {x : ℕ} (h : x < m) :
    v * u x = v * u 0 + ∑ j ∈ range (m-1), inc u j * (if j+1 ≤ x then v else 0) := by
  have t : (range (m-1)).filter (fun j => j+1 ≤ x) = range x := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,t,← sum_mul]
  unfold inc
  rw [sum_range_sub]
  ring

theorem layer_sum (w : Weight (N+1) m) (u : ℕ → ℝ) {i : ℕ} (h : i ≤ N) :
    transform w u i = (∑ f, w f) * u 0 + ∑ j ∈ range (m-1), inc u j * tail w (j+1) i := by
  have hi : i < N+1 := by omega
  simp only [transform,atCol,tail,hi,↓reduceDIte]
  simp_rw [mul_sum]
  rw [sum_comm (s := range (m-1)),sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  exact layers _ _ (depth_bound _ _)

def array (w : Weight (N+1) m) (u : ℕ → ℝ) (r k : ℕ) :=
  ∑ j ∈ range (m-1), inc u j * A w (j+1) r k

theorem array_step (e : Exchangeable w) (u : ℕ → ℝ) (r k : ℕ) (p : r+k < N) :
    array w u r k = array w u (r+1) k + array w u r (k+1) := by
  unfold array
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [recurrence e (j+1) p,mul_add]

theorem array_nonneg (a : ∀ f, 0 ≤ w f) {u : ℕ → ℝ} (l : Monotone u) (r k : ℕ) :
    0 ≤ array w u r k := by
  apply sum_nonneg
  intro j _
  exact mul_nonneg (sub_nonneg.mpr (l (Nat.le_succ j))) (mass_nonneg a _)

def combined (e : Exchangeable w) (a : ∀ f, 0 ≤ w f) {u : ℕ → ℝ} (l : Monotone u) :
    Profile N (transform w u) where
  a := array w u
  c := (∑ f, w f) * u 0 + ∑ j ∈ range (m-1), inc u j * ((∑ f, w f) + A w (j+1) N 0)
  base := by
    intro i h
    rw [layer_sum w u h]
    unfold array
    rw [add_sub_assoc,add_sub_assoc,← sum_sub_distrib,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [tail_identity e (by omega) i h,mul_sub,mul_sub]
  split := array_step e _
  nonneg := fun r k _ => array_nonneg a l r k

theorem transform_signs (e : Exchangeable w) (a : ∀ f, 0 ≤ w f) {u : ℕ → ℝ} (l : Monotone u) :
    Signs N (transform w u) := (combined e a l).signs

theorem strict_transform (e : Exchangeable w) (a : ∀ f, 0 < w f) {u : ℕ → ℝ} (l : Monotone u)
    (p : ∃ j, j+1 < m ∧ u j < u (j+1)) : StrictSigns N (transform w u) := by
  apply (combined e (fun f => (a f).le) l).strict
  intro r k v
  change 0 < array w u r k
  unfold array
  apply sum_pos'
  · intro j _
    exact mul_nonneg (sub_nonneg.mpr (l (Nat.le_succ j))) (mass_nonneg (fun f => (a f).le) _)
  obtain ⟨j,h,z⟩ := p
  exact ⟨j,mem_range.mpr (by omega),mul_pos (sub_pos.mpr z) (pattern_pos a (by omega) h v)⟩

end
end Water
