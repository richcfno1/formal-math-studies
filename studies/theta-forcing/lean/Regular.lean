import ThetaFold
import Kernel

/-! The full contribution of branch pairs in a regular host. -/

namespace Theta
noncomputable section

/-- Pair the distinguished length with each list entry in turn. -/
def oneScore (ρ : ℝ) (q : ℕ → ℝ) (i : ℕ) : List ℕ → ℝ
  | [] => 0
  | j :: L => ρ ^ (2 * L.sum) * q (i + j) + ρ ^ (2 * j) * oneScore ρ q i L

/-- Each unordered pair of positions contributes once. Every unchosen position
supplies its constant-density factor. -/
def pairScore (ρ : ℝ) (q : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | i :: L => oneScore ρ q i L + ρ ^ (2 * i) * pairScore ρ q L

theorem oneScore_mono {ρ : ℝ} {q r : ℕ → ℝ} (hρ : 0 ≤ ρ) (h : ∀ n, 2 ≤ n → q n ≤ r n)
    (i : ℕ) (hi : 0 < i) (L : List ℕ) (hL : ∀ k ∈ L, 0 < k) :
    oneScore ρ q i L ≤ oneScore ρ r i L := by
  induction L with
  | nil => exact le_rfl
  | cons j L ih =>
    obtain ⟨hj, hL⟩ := List.forall_mem_cons.mp hL
    exact add_le_add (mul_le_mul_of_nonneg_left (h (i + j) (by omega)) (pow_nonneg hρ _))
      (mul_le_mul_of_nonneg_left (ih hL) (pow_nonneg hρ _))

theorem pairScore_mono {ρ : ℝ} {q r : ℕ → ℝ} (hρ : 0 ≤ ρ) (h : ∀ n, 2 ≤ n → q n ≤ r n)
    (L : List ℕ) (hL : ∀ k ∈ L, 0 < k) :
    pairScore ρ q L ≤ pairScore ρ r L := by
  induction L with
  | nil => exact le_rfl
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.forall_mem_cons.mp hL
    exact add_le_add (oneScore_mono hρ h i hi L hL)
      (mul_le_mul_of_nonneg_left (ih hL) (pow_nonneg hρ _))

variable {V : Type} [Fintype V]

def centeredPath (W : Host V) (n : ℕ) (x y : V) := path W (n - 1) x y - p W ^ n

def pathGap (W : Host V) (n : ℕ) :=
  hs (fun x y => path W (n - 1) x y - p W ^ n)

theorem regular_root (W : Host V) (hr : ∀ x, deg W x = p W) (t : Tree) (x : V) :
    root W t x = p W ^ edges t := by
  induction t generalizing x with
  | point => simp [root, edges]
  | edge t ih =>
    simp only [root, edges, step, ih, avg_mul_right, pow_succ]
    rw [show avg (W.w x) = p W from hr x, mul_comm]
  | fork t u ih jh => simp only [root, edges, ih, jh, pow_add]

theorem paired_eq_theta (W : Host V) (L : List ℕ) :
    paired W L (fun _ => 1) = theta W (L.map fun k => 2 * k) := by
  simp only [theta, paired, List.map_map, Function.comp_def, one_mul]

variable [Nonempty V]

/-- Composition of the two centered half-paths leaves a single centered path. -/
theorem centered_comp (W : Host V) (hr : ∀ x, deg W x = p W) (i j : ℕ)
    (hi : 0 < i) (hj : 0 < j) (z w : V) :
    (avg fun x => centeredPath W i x z * centeredPath W j x w) =
      centeredPath W (i + j) z w := by
  have h₁ : (avg fun x => path W (i - 1) x z * path W (j - 1) x w) =
      path W (i + j - 1) z w := by
    simp only [path_symm W (i - 1) _ z]
    rw [path_test]
    change walk W (i - 1 + 1) (walk W (j - 1) (fun x => W.w x w)) z = _
    rw [walk_stack, show i - 1 + 1 + (j - 1) = i + j - 1 by omega]
    rfl
  have h₂ (k : ℕ) (hk : 0 < k) (y : V) :
      (avg fun x => path W (k - 1) x y) = p W ^ k := by
    simp only [path_symm W (k - 1) _ y, arm_avg W k hk, regular_root W hr, arm_edges]
  simp only [centeredPath, sub_mul, mul_sub, avg_sub, avg_mul_right, avg_mul, avg_const,
    h₁, h₂ i hi, h₂ j hj, pow_add]
  ring

/-- Splitting a branch into its constant and centered parts. -/
theorem paired_split (W : Host V) (hr : ∀ x, deg W x = p W) (k : ℕ)
    (hk : 0 < k) (L : List ℕ) (f : V → ℝ) :
    paired W (k :: L) f = p W ^ (2 * k) * paired W L f +
      avg fun z => paired W L (fun x => f x * centeredPath W k x z) := by
  have hg (x y : V) :
      (avg fun z => centeredPath W k x z * centeredPath W k y z) =
        path W (2 * k - 1) x y - p W ^ (2 * k) := by
    rw [two_mul, ← show centeredPath W (k + k) x y =
        path W (k + k - 1) x y - p W ^ (k + k) from rfl,
        ← centered_comp W hr k k hk hk]
    apply congrArg avg
    funext z
    unfold centeredPath
    rw [path_symm W _ x, path_symm W _ y]
  rw [add_comm, ← sub_eq_iff_eq_add]
  simp only [paired, List.map_cons, List.prod_cons]
  conv_rhs => rw [avg_swap]
  rw [← avg_mul, ← avg_sub]
  apply congrArg avg
  funext x
  conv_rhs => rw [avg_swap]
  rw [← avg_mul, ← avg_sub]
  apply congrArg avg
  funext y
  let P := (L.map fun j => path W (2 * j - 1) x y).prod
  trans f x * f y * P * (avg fun z => centeredPath W k x z * centeredPath W k y z)
  · rw [hg]; unfold P; ring
  rw [← avg_mul]
  apply congrArg avg
  funext z
  unfold P
  ring

theorem regular_project (W : Host V) (hr : ∀ x, deg W x = p W) (L : List ℕ)
    (hL : ∀ k ∈ L, 0 < k) (f : V → ℝ) :
    p W ^ (2 * L.sum) * (avg f) ^ 2 ≤ paired W L f := by
  have h := paired_project W L f hL
  simp only [regular_root W hr, bunch_edges, avg_mul_right, mul_pow] at h
  rw [mul_comm, Nat.mul_comm, pow_mul]
  exact h

/-- Keep a second centered branch, wherever it occurs. -/
theorem regular_partners (W : Host V) (hr : ∀ x, deg W x = p W)
    (i : ℕ) (hi : 0 < i) (L : List ℕ) (hL : ∀ k ∈ L, 0 < k) :
    oneScore (p W) (pathGap W) i L ≤
      avg fun z => paired W L (fun x => centeredPath W i x z) := by
  induction L with
  | nil =>
    exact avg_nonneg fun z => le_trans (sq_nonneg _) (paired_project W [] _ hL)
  | cons j L ih =>
    obtain ⟨hj, hL⟩ := List.forall_mem_cons.mp hL
    simp only [oneScore, paired_split W hr j hj, avg_add, avg_mul]
    rw [add_comm]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih hL) (pow_nonneg (p_lo W) _)) ?_
    rw [pathGap, hs_rows]
    simp only [energy, ← avg_mul]
    apply avg_mono
    intro z
    apply avg_mono
    intro w
    have h := regular_project W hr L hL (fun x =>
      centeredPath W i x z * centeredPath W j x w)
    rw [centered_comp W hr i j hi hj] at h
    exact h

/-- The excess dominates the sum over all unordered pairs of branches. -/
theorem regular_pairs (W : Host V) (L : List ℕ) (hr : ∀ x, deg W x = p W)
    (hL : ∀ k ∈ L, 0 < k) :
    p W ^ (2 * L.sum) + pairScore (p W) (pathGap W) L ≤ paired W L (fun _ => 1) := by
  induction L with
  | nil => simp [paired, pairScore, avg_const]
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.forall_mem_cons.mp hL
    rw [paired_split W hr i hi]
    simp only [one_mul, pairScore, List.sum_cons, Nat.mul_add, pow_add]
    have h := add_le_add (mul_le_mul_of_nonneg_left (ih hL) (pow_nonneg (p_lo W) (2 * i)))
      (regular_partners W hr i hi L hL)
    rw [mul_add, add_assoc, add_comm (_ * pairScore _ _ _)] at h
    exact h

end
end Theta
