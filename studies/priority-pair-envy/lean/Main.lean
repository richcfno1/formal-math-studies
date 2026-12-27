import Stability
import Uniform

/-! Position marginals of arbitrary random orders and an affine minimax certificate. -/
noncomputable section
namespace Priority
open Finset

section Aggregation

variable {I : Type} [Fintype I] (N : ℕ) (Q : I → Lottery)

def Balanced := ∀ i j, i ≤ j → j < N →
  (∑ a, (Q a).ab i j) = 1 ∧ (∑ a, (Q a).ba i j) = 1

theorem tri_sum (f : I → ℕ → ℕ → ℝ) :
    (∑ a, tri N (f a)) = tri N (fun i j => ∑ a, f a i j) := by
  unfold tri
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem test_sum (h : Balanced N Q) (C : ℝ) (k p : ℕ) :
    (∑ a, test (Q a) N C k p) = test flat N C k p := by
  unfold test
  rw [tri_sum N (fun a => row (Q a) C k p)]
  apply tri_congr
  intro i j hi hj
  obtain ⟨ha,hb⟩ := h i j hi hj
  simp only [row,flat,sum_add_distrib,← sum_mul,ha,hb]

theorem size_sum (h : Balanced N Q) :
    (∑ a, size (Q a) N) = (N : ℝ)*(N+1) := by
  rw [← mass_flat]
  unfold size
  rw [tri_sum N (fun a i j => (Q a).ab i j + (Q a).ba i j)]
  apply tri_congr
  intro i j hi hj
  obtain ⟨ha,hb⟩ := h i j hi hj
  simp only [flat,sum_add_distrib,ha,hb]

/-- The particular scripts below have identical outsider rankings throughout the horizon. -/
def Anonymous (C z : ℝ) := ∀ a k, k ≤ N →
  envy (Q a) N C (script k (N+1)) (value k) ≤ z * size (Q a) N

theorem anonymous_script (k t : ℕ) (ht : t < N) :
    (script k (N+1)).other t = first k := by
  simp [script,ht.ne]

theorem anonymous_sum (h : Balanced N Q) (C : ℝ) {k : ℕ} (hk : k ≤ N) :
    (∑ a, envy (Q a) N C (script k (N+1)) (value k)) = frontier N C k := by
  simp_rw [scripted_envy _ _ _ _ _ (by omega : k < N+1)]
  rw [test_sum _ _ h,last_test _ _ _ hk]

theorem minimax (h : Balanced N Q) {C z : ℝ} (hc : 1 ≤ C) (hz : 0 ≤ z)
    (hs : Anonymous N Q C z) : Fair flat N C (z * size flat N) := by
  rw [uniform_iff _ _ hc (mul_nonneg hz (size_nn _ _))]
  intro k hk
  rw [← anonymous_sum N Q h C hk,mass_flat,← size_sum N Q h,mul_sum]
  exact sum_le_sum fun a _ => hs a k hk

theorem equalizers (h : Balanced N Q) {C z : ℝ} (hs : Anonymous N Q C z)
    {k : ℕ} (hk : k ≤ N) (he : frontier N C k = z * size flat N) (a : I) :
    envy (Q a) N C (script k (N+1)) (value k) = z * size (Q a) N := by
  rw [← anonymous_sum N Q h C hk,mass_flat,← size_sum N Q h,mul_sum] at he
  exact (hs a k hk).eq_of_not_lt fun ha => he.not_lt
    (sum_lt_sum (fun b _ => hs b k hk) ⟨a,mem_univ _,ha⟩)

end Aggregation

abbrev Pair (N : ℕ) := Fin (N+1) × Fin (N+1)

structure Orders (N : ℕ) (T : Type) [Fintype T] where
  rank : T → Equiv.Perm (Fin (N+1))
  w : T → ℝ
  nn : ∀ t, 0 ≤ w t
  mass : (∑ t, w t) = 1

variable {N : ℕ} {T : Type} [Fintype T] (R : Orders N T)

def spot (t : T) (i j : ℕ) : Pair N :=
  if h : i ≤ j ∧ j < N then
    (R.rank t ⟨i,by omega⟩, R.rank t ⟨j+1,by omega⟩)
  else (0,0)

def cell (a : Pair N) (i j : ℕ) : ℝ := ∑ t, if a = spot R t i j then R.w t else 0

theorem cell_nn (a : Pair N) (i j : ℕ) : 0 ≤ cell R a i j := by
  apply sum_nonneg
  intro t _
  split
  · exact R.nn t
  · exact le_rfl

def marginal (a : Pair N) : Lottery := ⟨cell R a,cell R a.swap,cell_nn _ _,cell_nn _ _⟩

theorem orders_balanced : Balanced N (marginal R) := by
  intro i j _ _
  constructor
  · simp only [marginal,cell]
    rw [sum_comm]
    simp [R.mass]
  · simp only [marginal,cell]
    rw [sum_comm]
    simp [show ∀ a b : Pair N, a.swap = b ↔ a = b.swap by simp [Prod.swap_eq_iff_eq_swap],
      R.mass]

theorem order_minimax {C z : ℝ} (hc : 1 ≤ C) (hz : 0 ≤ z)
    (hs : Anonymous N (marginal R) C z) :
    Fair flat N C (z * ((N : ℝ)*(N+1))) := by
  rw [← mass_flat]
  exact minimax _ _ (orders_balanced R) hc hz hs

theorem atom_mass (a : Pair N) (t : T) :
    tri N (fun i j => if a = spot R t i j then R.w t else 0) =
      if (R.rank t).symm a.1 < (R.rank t).symm a.2 then R.w t else 0 := by
  let x := (R.rank t).symm a.1
  let y := (R.rank t).symm a.2
  have he (i j : ℕ) (hi : i ≤ j) (hj : j < N) :
      a = spot R t i j ↔ x.val = i ∧ y.val = j+1 := by
    simp only [spot,hi,hj,and_self,dite_true,Prod.ext_iff,← Equiv.symm_apply_eq,Fin.ext_iff]
    rfl
  change _ = if x < y then R.w t else 0
  split
  · rename_i h
    rw [tri,sum_eq_single_of_mem (y.val-1) (mem_range.mpr (by omega))]
    · rw [sum_eq_single_of_mem x.val (mem_range.mpr (by omega)),
        ite_eq_left ((he _ _ (by omega) (by omega)).mpr ⟨rfl,by omega⟩)]
      intro i hi hne
      have := mem_range.mp hi
      rw [ite_eq_right (by rw [he _ _ (by omega) (by omega)]; omega)]
    · intro j hj hne
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      have := mem_range.mp hj
      rw [ite_eq_right (by rw [he _ _ (by omega) (by omega)]; omega)]
  · unfold tri
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    have := mem_range.mp hj
    dsimp only
    rw [ite_eq_right (by rw [he _ _ (by omega) (by omega)]; omega)]

theorem marginal_size (a : Pair N) :
    size (marginal R a) N = if a.1 = a.2 then 0 else 1 := by
  rw [size,tri_add]
  simp only [marginal]
  unfold cell
  rw [← tri_sum N (fun t i j => if a = spot R t i j then R.w t else 0),
    ← tri_sum N (fun t i j => if a.swap = spot R t i j then R.w t else 0)]
  simp_rw [atom_mass]
  rw [← sum_add_distrib]
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [← R.mass]
    apply sum_congr rfl
    intro t _
    have he := (R.rank t).symm.injective.ne h
    rcases lt_or_gt_of_ne he with h|h
    · simp [h,not_lt.mpr h.le]
    · simp [h,not_lt.mpr h.le]

theorem bad_ordered_pair {C z : ℝ} (hc : 1 ≤ C) (hz : 0 ≤ z)
    (hn : ¬ Fair flat N C (z * ((N : ℝ)*(N+1)))) :
    ∃ a : Pair N, a.1 ≠ a.2 ∧ ∃ k ≤ N, z <
      envy (marginal R a) N C (script k (N+1)) (value k) := by
  by_contra! hh
  apply hn
  apply order_minimax R hc hz
  intro a k hk
  by_cases ha : a.1 = a.2
  · have hs : envy (marginal R a) N C (script k (N+1)) (value k) = 0 := by
      rw [scripted_envy _ _ _ _ _ (by omega)]
      have h0 : size (marginal R a) N = 0 := by simp [marginal_size,ha]
      have hzero (i j : ℕ) (hi : i ≤ j) (hj : j < N) :
          (marginal R a).ab i j = 0 ∧ (marginal R a).ba i j = 0 := by
        let f := fun s t => (marginal R a).ab s t + (marginal R a).ba s t
        have h1 (s t) : 0 ≤ f s t := add_nonneg (cell_nn _ _ _ _) (cell_nn _ _ _ _)
        have h2 : f i j ≤ size (marginal R a) N :=
          (single_le_sum (f := fun s => f s j) (fun s _ => h1 s j)
            (mem_range.mpr (by omega : i < j+1))).trans
          (single_le_sum (f := fun t => ∑ s ∈ range (t+1), f s t)
            (fun t _ => sum_nonneg fun s _ => h1 s t) (mem_range.mpr hj))
        rw [h0] at h2
        unfold f at h2
        constructor <;> linarith [(marginal R a).hab i j,(marginal R a).hba i j]
      apply Eq.trans _ (show tri N (fun _ _ => 0) = 0 by simp [tri])
      apply tri_congr
      intro i j hi hj
      obtain ⟨h1,h2⟩ := hzero i j hi hj
      simp [row,h1,h2]
    simp [hs,marginal_size,ha]
  · simpa [marginal_size,ha] using hh a ha k hk

end Priority
