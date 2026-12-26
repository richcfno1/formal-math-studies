import Minimax

noncomputable section
namespace Preview
variable {ι : Type*} [Fintype ι]

namespace Net
variable (G : Net ι)

variable [DecidableEq ι]

/-- Stop on A, continue everywhere else, without clipping the continuation value. -/
def rule (A : Finset ι) (W f x : ι → ℝ) (i : ι) :=
  if i ∈ A then W i else f i + G.mix x i

omit [DecidableEq ι] in
theorem linear_box (W f : ι → ℝ) :
    ∃ v, (0 : ι → ℝ) ≤ v ∧ ∀ i, |W i| ≤ v i ∧ |f i| + G.mix v i ≤ v i := by
  let a := fun i => |W i| / G.w i + |f i| / (G.w i - G.mix G.w i)
  have hm (i : ι) : 0 < G.w i - G.mix G.w i := sub_pos.mpr (G.strict i)
  have ha (i : ι) : 0 ≤ a i := add_nonneg (div_nonneg (abs_nonneg _) (G.pos i).le)
    (div_nonneg (abs_nonneg _) (hm i).le)
  let t := ∑ i, a i
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => ha i
  refine ⟨t • G.w,fun i => mul_nonneg ht (G.pos i).le,?_⟩
  intro i
  have hb : a i ≤ t := Finset.single_le_sum (f := a) (fun j _ => ha j)
    (Finset.mem_univ i)
  rw [G.mix_smul]
  simp only [Pi.smul_apply,smul_eq_mul]
  constructor
  · exact (div_le_iff₀ (G.pos i)).mp ((le_add_of_nonneg_right
      (div_nonneg (abs_nonneg _) (hm i).le)).trans hb)
  · have he := (div_le_iff₀ (hm i)).mp ((le_add_of_nonneg_left
      (div_nonneg (abs_nonneg _) (G.pos i).le)).trans hb)
    linarith

theorem rule_possible (A : Finset ι) (W f : ι → ℝ) : ∃ x, G.rule A W f x = x := by
  obtain ⟨v,hv,he⟩ := G.linear_box W f
  apply between (l := -v) (u := v)
  · intro x y h i
    simp only [rule]
    split
    · exact le_rfl
    exact add_le_add_right (G.mono h i) _
  · have hn : G.mix (-v) = -G.mix v := by simpa [mix_zero] using G.mix_sub 0 v
    intro i
    simp only [rule,hn,Pi.neg_apply]
    split
    · exact (abs_le.mp (he i).1).1
    linarith only [(he i).2,neg_le_abs (f i)]
  · intro i
    simp only [rule]
    split
    · exact (abs_le.mp (he i).1).2
    linarith only [(he i).2,le_abs_self (f i)]
  exact symmetric hv

def policy (A : Finset ι) (W f : ι → ℝ) := (G.rule_possible A W f).choose

theorem bellman (A : Finset ι) (W f : ι → ℝ) (i : ι) :
    G.policy A W f i = if i ∈ A then W i else f i + G.mix (G.policy A W f) i :=
  congrFun (G.rule_possible A W f).choose_spec.symm i

variable {x y W f : ι → ℝ} {A : Finset ι}

theorem rule_le (hx : x ≤ G.rule A W f x) (hy : G.rule A W f y ≤ y) : x ≤ y := by
  apply G.compare
  intro i hi
  have h₁ := hx i
  have h₂ := hy i
  simp only [rule] at h₁ h₂
  split at h₁ <;> rename_i h <;> simp only [h,ite_true,ite_false] at h₂ <;> linarith

theorem policy_test (h : ∀ i, x i = G.rule A W f x i) : x = G.policy A W f := by
  have he : G.rule A W f (G.policy A W f) = G.policy A W f :=
    (G.rule_possible A W f).choose_spec
  exact le_antisymm (G.rule_le (fun i => (h i).le) he.le)
    (G.rule_le he.ge (fun i => (h i).ge))

theorem policy_pos (A : Finset ι) (hw : 0 ≤ W) (hf : 0 ≤ f) :
    0 ≤ G.policy A W f := by
  apply G.rule_le _ (show G.rule A W f (G.policy A W f) ≤ G.policy A W f from
    (G.rule_possible A W f).choose_spec.le)
  intro i
  simp only [rule,mix_zero,Pi.zero_apply,add_zero]
  split
  · exact hw i
  · exact hf i

omit [DecidableEq ι] in
theorem half_eq (hw : 0 ≤ W) (hf : 0 ≤ f) (i : ι) :
    G.sol 0 W f i = min (W i) (f i + G.mix (G.sol 0 W f) i) := by
  have he : 0 ≤ f i + G.mix (G.sol 0 W f) i :=
    add_nonneg (hf i) (G.mix_pos (G.lower hw f) i)
  rw [G.eqn, Pi.zero_apply, max_eq_right he]

theorem dominated (A : Finset ι) (hw : 0 ≤ W) (hf : 0 ≤ f) :
    G.sol 0 W f ≤ G.policy A W f := by
  apply G.rule_le _ (show G.rule A W f (G.policy A W f) ≤ G.policy A W f from
    (G.rule_possible A W f).choose_spec.le)
  intro i
  rw [G.half_eq hw hf]
  unfold rule
  split
  · exact min_le_left ..
  · exact min_le_right ..

theorem greedy_stop (hw : 0 ≤ W) (hf : 0 ≤ f) : ∃ A, G.sol 0 W f = G.policy A W f := by
  classical
  refine ⟨Finset.univ.filter (fun i => G.sol 0 W f i = W i), G.policy_test ?_⟩
  intro i
  simp only [rule,Finset.mem_filter,Finset.mem_univ,true_and]
  split
  · assumption
  rename_i h
  apply le_antisymm _ (G.below ((G.upper 0 W f i).lt_of_ne h))
  exact (G.half_eq hw hf i).le.trans (min_le_right ..)

end Net
end Preview
