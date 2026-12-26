import Profiles

/-! Weighted symmetrization of the in-star and out-star on three vertices.
The ordered leaves are sampled independently and may coincide.
See Huang, arXiv:1303.3101, Lemma 2.1 for cloning in the one-direction case. -/
noncomputable section
open Classical
namespace Layer

structure Digraph (I : Type) where
  arc : I → I → Prop
  asym : ∀ {i j}, arc i j → ¬arc j i

variable {I : Type} (D : Digraph I) (t : ℝ)

def Apart (i j : I) := ¬D.arc i j ∧ ¬D.arc j i

theorem no_loop (i : I) : ¬D.arc i i := fun h => D.asym h h

theorem apart_self (i : I) : Apart D i i := ⟨no_loop D i,no_loop D i⟩

theorem apart_flip {i j : I} (h : Apart D i j) : Apart D j i := ⟨h.2,h.1⟩

def starKernel (x i j : I) : ℝ :=
  (if Apart D i j ∧ D.arc x i ∧ D.arc x j then 1 else 0) +
  (if Apart D i j ∧ D.arc i x ∧ D.arc j x then t else 0)

def bend (x i j : I) : ℝ :=
  starKernel D t x i i + starKernel D t x j j -
    starKernel D t x i j - starKernel D t x j i

theorem bend_eq (x : I) {i j : I} (h : Apart D i j) :
    bend D t x i j = (if D.arc x i ↔ D.arc x j then 0 else 1) +
      (if D.arc i x ↔ D.arc j x then 0 else t) := by
  simp only [bend,starKernel,h,apart_flip D h,apart_self,true_and]
  by_cases a : D.arc x i <;> by_cases b : D.arc x j <;>
    by_cases c : D.arc i x <;> by_cases d : D.arc j x <;>
    simp [a,b,c,d]
  ring

theorem bend_twin (ht : 0 < t) (x : I) {i j : I} (h : Apart D i j) :
    0 ≤ bend D t x i j ∧
      (bend D t x i j = 0 ↔ (D.arc x i ↔ D.arc x j) ∧ (D.arc i x ↔ D.arc j x)) := by
  rw [bend_eq D t x h]
  split_ifs with a b b
  · exact ⟨by norm_num,iff_of_true (by ring) ⟨a,b⟩⟩
  · exact ⟨by linarith,iff_of_false (by linarith) (fun h₀ => b h₀.2)⟩
  · exact ⟨by norm_num,iff_of_false (by norm_num) (fun h₀ => a h₀.1)⟩
  · exact ⟨by linarith,iff_of_false (by linarith) (fun h₀ => a h₀.1)⟩

variable (w : I → ℝ)

def shift (b : ℝ) (i j x : I) : ℝ :=
  w x + (if x = i then b else 0) - (if x = j then b else 0)

def merge (i j : I) := shift w (w j) i j

theorem merge_flip (i j : I) : merge w j i = shift w (-w i) i j := by
  funext x
  simp only [merge,shift]
  split_ifs <;> ring

variable [Fintype I]

def leaves (x : I) : ℝ := ∑ i, w i * ∑ j, w j * starKernel D t x i j

def starScore : ℝ := ∑ x, w x * leaves D t w x

def curvature (i j : I) : ℝ := ∑ x, w x * bend D t x i j

theorem shift_sum (b : ℝ) (i j : I) (f : I → ℝ) :
    (∑ x, shift w b i j x * f x) = (∑ x, w x * f x) + b * (f i - f j) := by
  simp only [shift,sub_mul,add_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem merge_mass (i j : I) : (∑ x, merge w i j x) = ∑ x, w x := by
  simpa [merge] using shift_sum w (w j) i j (fun _ => 1)

def slope (x i j : I) : ℝ :=
  (∑ y, w y * (starKernel D t x y i - starKernel D t x y j)) +
    (∑ z, w z * starKernel D t x i z) - (∑ z, w z * starKernel D t x j z)

theorem leaves_shift (b : ℝ) (x i j : I) :
    leaves D t (shift w b i j) x =
    leaves D t w x + b * slope D t w x i j + b^2 * bend D t x i j := by
  rw [leaves,shift_sum]
  simp only [shift_sum]
  simp only [mul_add,mul_left_comm (w _) b,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold leaves slope bend
  ring

theorem leaves_locked (b : ℝ) {i j : I} (h : Apart D i j) (x : I)
    (hh : x = i ∨ x = j) :
    leaves D t (shift w b i j) x = leaves D t w x := by
  rw [leaves_shift]
  rcases hh with rfl | rfl <;>
    simp [slope,bend,starKernel,h.1,h.2,no_loop]

theorem score_shift (b : ℝ) {i j : I} (h : Apart D i j) :
    starScore D t (shift w b i j) = starScore D t w +
      b * ((∑ x, w x * slope D t w x i j) + leaves D t w i - leaves D t w j) +
      b^2 * curvature D t w i j := by
  rw [starScore,shift_sum,leaves_locked D t w b h i (.inl rfl),
    leaves_locked D t w b h j (.inr rfl)]
  simp only [leaves_shift,mul_add,mul_left_comm (w _) b,mul_left_comm (w _) (b^2),
    Finset.sum_add_distrib,← Finset.mul_sum]
  unfold starScore curvature
  ring

/-- The weighted average over both cloning directions records their exact gain. -/
theorem merge_identity {i j : I} (h : Apart D i j) :
    w i * starScore D t (merge w i j) + w j * starScore D t (merge w j i) =
      (w i + w j) * (starScore D t w + w i * w j * curvature D t w i j) := by
  rw [merge_flip w i j,merge,score_shift D t w _ h,score_shift D t w _ h]
  ring

theorem merge_gain {i j : I} (h : Apart D i j) (hi : 0 < w i) (hj : 0 < w j) :
    starScore D t w + w i * w j * curvature D t w i j ≤ starScore D t (merge w i j) ∨
    starScore D t w + w i * w j * curvature D t w i j ≤ starScore D t (merge w j i) := by
  by_contra! h₀
  have hv := add_lt_add (mul_lt_mul_of_pos_left h₀.1 hi) (mul_lt_mul_of_pos_left h₀.2 hj)
  rw [merge_identity D t w h,← add_mul] at hv
  exact lt_irrefl _ hv

theorem curvature_nn (ht : 0 < t) {i j : I} (h : Apart D i j)
    (hw : ∀ x, 0 ≤ w x) : 0 ≤ curvature D t w i j :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (bend_twin D t ht x h).1

theorem curvature_zero (ht : 0 < t) {i j : I} (h : Apart D i j)
    (hw : ∀ x, 0 ≤ w x) :
    curvature D t w i j = 0 ↔ ∀ x, 0 < w x →
      (D.arc x i ↔ D.arc x j) ∧ (D.arc i x ↔ D.arc j x) := by
  rw [curvature,Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => mul_nonneg (hw x) (bend_twin D t ht x h).1)]
  constructor
  · intro h₀ x hx
    exact (bend_twin D t ht x h).2.mp ((mul_eq_zero.mp (h₀ x (Finset.mem_univ x))).resolve_left hx.ne')
  · intro hh x _
    rcases (hw x).eq_or_lt with hx | hx
    · rw [← hx,zero_mul]
    · rw [(bend_twin D t ht x h).2.mpr (hh x hx),mul_zero]

end Layer
