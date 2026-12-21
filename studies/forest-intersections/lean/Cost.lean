import Weights
import Restrict

/-! # Cost of retaining all rows containing one coordinate -/

namespace ForestMeet
open Finset
noncomputable section

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def score (A B : Model ι) : ℝ := ∑ j, (A.p j * B.w j + A.w j * B.p j)

omit [DecidableEq ι] in
theorem score_swap (A B : Model ι) : score A B = score B A := by
  refine sum_congr rfl fun j _ => ?_
  ring

theorem score_add (A B X : Model ι) : score (parallel A B) X = score A X + score B X := by
  unfold score
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [parallel]
  ring

theorem total_loss {A B X : Model ι} (ha : Valid A) (hb : Valid B) (hx : Valid X)
    (hu : ∀ j, A.p j ≤ B.p j)
    (hw : ∀ j, (B.n : ℝ)*B.w j ≤ A.n*A.w j) (hn : B.n ≤ A.n) :
    (A.n : ℝ)*(score A X - score B X) ≤ massLog A.n - massLog B.n := by
  have hu' (j : ι) : 0 ≤ (A.n : ℝ)*A.w j - B.n*B.w j := sub_nonneg.mpr (hw j)
  have hn' : (B.n : ℝ) ≤ A.n := by exact_mod_cast hn
  calc
    _ ≤ ∑ j, ((A.n : ℝ)*A.w j - B.n*B.w j) := by
      unfold score
      rw [← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun j _ => ?_
      have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu j)) (w_nonneg hx j)
      have h₂ := mul_le_of_le_one_right (hu' j) (p_le hx j)
      have h₃ := mul_le_mul_of_nonneg_right hn'
        (mul_nonneg (w_nonneg hb j) (p_nonneg hx j))
      linarith only [h₂, h₃, mul_nonpos_of_nonneg_of_nonpos (real_pos ha).le h₁]
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_w ha, sum_w hb]; rfl

def Retains (A X : Model ι) (i : ι) (M : ℕ) : Prop :=
  ∃ B : Model ι, Valid B ∧ B.top = A.top ∧ B.rows ⊆ A.rows ∧
    (∀ x ∈ B.rows, i ∈ x) ∧ B.n ≤ A.n ∧
    score A X - score B X ≤ (1 - A.p i) * toll M

theorem small_retains {A X : Model ι} (ha : Valid A) (hx : Valid X)
    {i : ι} (hi : i ∈ A.top) {M : ℕ} (hm : A.n ≤ M) : Retains A X i M := by
  obtain ⟨B,hb,ht,hs,hi',hn,he,hu,hw⟩ := select_row ha hi
  refine ⟨B,hb,ht,hs,hi',hn,?_⟩
  apply (mul_le_mul_iff_right₀ (real_pos ha)).mp
  refine (total_loss ha hb hx hu hw hn).trans ?_
  rw [← mul_assoc, mul_sub, mul_one, ← he]
  rcases hn.eq_or_lt with h | h
  · rw [h, sub_self, sub_self, zero_mul]
  · apply loss
    · exact_mod_cast (n_pos hb : 1 ≤ B.n)
    · exact_mod_cast (h : B.n+1 ≤ A.n)
    · exact_mod_cast hm

theorem add_retains {A B X : Model ι} {i : ι} {M : ℕ}
    (hb : Valid B) (h : Disjoint A.top B.top) (hi : i ∈ A.top)
    (hr : Retains A X i M) : Retains (parallel A B) X i M := by
  obtain ⟨C,hc,ht,hs,hi',hn,hcost⟩ := hr
  have hbi := p_off hb (disjoint_left.mp h hi)
  refine ⟨parallel C B, Valid.prod hc hb (ht.symm ▸ h), ?_, ?_, ?_,
    Nat.mul_le_mul_right B.n hn, ?_⟩
  · simp only [parallel, ht]
  · intro x hmem
    obtain ⟨u,hu,v,hv,rfl⟩ := parallel_row_iff.mp hmem
    exact parallel_row_iff.mpr ⟨u, hs hu, v, hv, rfl⟩
  · intro x hmem
    obtain ⟨u,hu,v,_,rfl⟩ := parallel_row_iff.mp hmem
    exact mem_union_left _ (hi' _ hu)
  · rw [score_add, score_add, add_sub_add_right_eq_sub]
    simpa only [parallel, hbi, add_zero] using hcost

/-- The cost bound depends on the largest component, even when
the number of rows in the entire forest is much larger. -/
theorem retain {A X : Model ι} (ha : Valid A) (hx : Valid X)
    {i : ι} (hi : i ∈ A.top) {M : ℕ} (hm : A.scale ≤ M) : Retains A X i M := by
  induction ha with
  | leaf s => exact small_retains (.leaf _) hx hi hm
  | root h hk _ => exact small_retains (.root h hk) hx hi hm
  | @prod A B ha hb hd ia ib =>
    rcases mem_union.mp hi with h | h
    · exact add_retains hb hd h (ia h ((le_max_left _ _).trans hm))
    · rw [parallel_swap]
      exact add_retains ha hd.symm h (ib h ((le_max_right _ _).trans hm))

end
end ForestMeet
