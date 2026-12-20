import Compare
noncomputable section
namespace Lah
open Polynomial Finset Filter
variable {n i j : ℕ} {u v w : ℕ → ℝ} {p q : ℝ[X]} {a b x y : ℝ}

theorem far_left (h : Roots n p u) (g : Roots n q v) :
    ∃ x < u 0, (-1:ℝ)^n * eval x (X*p+q) < 0 := by
  have hd : q.degree < (X*p).degree := by
    apply degree_lt_degree
    rw [natDegree_X_mul h.nonzero,h.degree,g.degree]
    omega
  have ht := (div_tendsto_atBot_zero_of_degree_lt hd).eventually_const_lt
    (show (-1:ℝ)<0 by norm_num)
  obtain ⟨x,hx,hq⟩ := ((eventually_lt_atBot (u 0)).and ht).exists
  have hx₀ := hx.trans_le ((h.mono (Nat.zero_le n) le_rfl).trans h.top.le)
  have hs : 0 < (-1:ℝ)^n * eval x p := by
    simpa using h.sign (Nat.zero_le n) (fun j hj => by omega)
      (fun j hj hj' => hx.trans_le (h.mono hj hj'.le))
  have hneg : (-1:ℝ)^n * eval x (X*p) < 0 := by
    rw [eval_mul,eval_X,mul_left_comm]
    exact mul_neg_of_neg_of_pos hx₀ hs
  have hn := right_ne_zero_of_mul hneg.ne
  change (-1:ℝ) < eval x q / eval x (X*p) at hq
  refine ⟨x,hx,?_⟩
  rw [eval_add,← mul_div_cancel₀ (eval x q) hn,← mul_one_add,← mul_assoc]
  exact mul_neg_of_neg_of_pos hneg (by linarith)

theorem upper_sign (h : Roots n p u) (g : Roots n q v) (hs : Shifts n u v) (hi : i ≤ n) :
    0 < (-1:ℝ)^(n-i) * eval (u i) (X*p+q) := by
  rw [eval_add,eval_mul,eval_X]
  rcases hi.eq_or_lt with rfl | hl
  · simpa [h.top] using g.zero
  rw [h.eval hl,mul_zero,zero_add]
  apply g.sign hi
  · intro j hj
    exact (hs _ (by omega)).2.trans_le (h.mono hj hi)
  intro j hj hj'
  exact (hs _ hl).1.trans_le (g.mono hj hj'.le)

theorem lower_sign (h : Roots n p u) (g : Roots n q v) (hs : Shifts n u v) (hi : i < n) :
    (-1:ℝ)^(n-(i+1)) * eval (v i) (X*p+q) < 0 := by
  rw [eval_add,g.eval hi,add_zero,eval_mul,eval_X,mul_left_comm]
  exact mul_neg_of_neg_of_pos (g.neg hi) (h.mid_sign hi (hs i hi).1 (hs i hi).2)

theorem locate_sum (h : Roots n p u) (g : Roots n q v) (hs : Shifts n u v) (hi : i < n+1) :
    ∃ t, (∀ j, i=j+1 → v j < t) ∧ t < u i ∧ eval t (X*p+q) = 0 := by
  cases i with
  | zero =>
    obtain ⟨x,hx,hneg⟩ := far_left h g
    obtain ⟨t,_,hu,he⟩ := between _ hx n hneg (upper_sign h g hs (Nat.zero_le n))
    exact ⟨t,by intros;omega,hu,he⟩
  | succ i =>
    have hi' : i < n := by omega
    obtain ⟨t,hv,hu,he⟩ := between _ (hs i hi').2 _ (lower_sign h g hs hi')
      (upper_sign h g hs hi')
    exact ⟨t,fun j hj => (show j=i by omega) ▸ hv,hu,he⟩

theorem merge (h : Roots n p u) (g : Roots n q v) (hs : Shifts n u v) :
    ∃ w, Roots (n+1) (X*p+q) w ∧ (∀ i ≤ n, w i < u i) ∧ (∀ i < n, v i < w (i+1)) := by
  classical
  let w (i : ℕ) := if hi : i < n+1 then (locate_sum h g hs hi).choose else 0
  have hw (i : ℕ) (hi : i ≤ n) : (∀ j, i=j+1 → v j < w i) ∧
      w i < u i ∧ eval (w i) (X*p+q) = 0 := by
    simpa [w,hi] using (locate_sum h g hs (show i < n+1 by omega)).choose_spec
  have hu : Nodes (n+1) w := by
    constructor
    · intro i j hij hj
      apply (hw i (by omega)).2.1.trans_le
      rcases hj.eq_or_lt with rfl|hl
      · simpa [w] using (h.mono (show i ≤ n by omega) le_rfl).trans h.top.le
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      exact (h.mono (j:=k) (by omega) (by omega)).trans
        ((hs k (by omega)).1.le.trans ((hw _ (by omega)).1 k rfl).le)
    simp [w]
  refine ⟨w,recover hu ?_ ?_ (fun i hi => (hw _ (by omega)).2.2),
    fun i hi => (hw i hi).2.1,fun i hi => (hw _ hi).1 i rfl⟩
  · simpa using g.zero
  exact (natDegree_add_le _ _).trans (by rw [natDegree_X_mul h.nonzero,h.degree,g.degree];omega)

end Lah
