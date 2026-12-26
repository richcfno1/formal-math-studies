import Distance

/-!
# A complete subgraph certificate

Some classes may include vertices outside the complete core. Restrict
the loss to each pair of consecutive core classes. For a fixed coloring,
the same scalar block argument works with zero deficits.
-/

namespace OddCut

open Finset
noncomputable section

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ} {d q : ℝ} {a : V → I}

def part (a : V → I) (K : V → Prop) (i : I) (x : V) : Prop := a x = i ∧ K x

def slice (a : V → I) (K : V → Prop) (b : V → Bool) (i : I) (t : Bool) (x : V) :
    Prop := part a K i x ∧ b x = t

def Core (A : V → V → ℝ) (a : V → I) (K : V → Prop) : Prop :=
  ∀ x y, K x → K y → Near (a x) (a y) → A x y = 1

theorem link_inside (hw : Prob w) (hk : Kernel A) {P Q U W : V → Prop}
    (hu : ∀ x, U x → P x) (hv : ∀ y, W y → Q y)
    (he : ∀ x, U x → ∀ y, W y → A x y = 1) :
    mass w U * mass w W ≤ link w A P Q := by
  rw [mass, mass, ← avg_mul]
  apply avg_mono hw
  intro x
  by_cases hx : U x
  · rw [bit_true hx, bit_true (hu x hx)]
    apply mul_le_mul_of_nonneg_left _ zero_le_one
    refine avg_mono hw fun y => ?_
    by_cases hy : W y
    · rw [bit_true hy, bit_true (hv y hy), he _ hx _ hy, one_mul]
    · rw [bit_false hy]
      exact mul_nonneg (bit_nonneg _) (hk.nonneg _ _)
  · rw [bit_false hx, zero_mul]
    exact mul_nonneg (bit_nonneg _) (avg_nonneg hw fun y =>
      mul_nonneg (bit_nonneg _) (hk.nonneg _ _))

theorem slice_sum (w : V → ℝ) (a : V → I) (K : V → Prop) (b : V → Bool)
    (i : I) (t : Bool) :
    mass w (slice a K b i t) + mass w (slice a K b i (!t)) = mass w (part a K i) := by
  unfold mass
  rw [← avg_add]
  congr 1
  funext x
  classical
  by_cases he : part a K i x <;> cases t <;> cases hb : b x <;> simp [slice, hb, bit, he]

theorem core_block (h : RingModel w A a d) {K : V → Prop} (hc : Core A a K)
    (hq : 0 ≤ q) (hm : ∀ i, q ≤ mass w (part a K i)) (b : V → Bool)
    (i : I) (t : Bool) :
    Block q (mass w (part a K i)) (mass w (part a K (nx i))) 0 0
      (mass w (slice a K b i t)) (mass w (slice a K b (nx i) t)) (arc w A a b i) := by
  have e (u : Bool) : mass w (slice a K b i u) * mass w (slice a K b (nx i) u) ≤
      link w A (piece a b i u) (piece a b (nx i) u) := by
    apply link_inside h.prob h.kernel (fun _ hx => ⟨hx.1.1,hx.2⟩)
      (fun _ hy => ⟨hy.1.1,hy.2⟩)
    intro x hx y hy
    exact hc x y hx.1.2 hy.1.2 (by rw [hx.1.1,hy.1.1];exact near_next _)
  have h1 := slice_sum w a K b i t
  have h2 := slice_sum w a K b (nx i) t
  have hn1 := mass_nonneg h.prob (slice a K b i (!t))
  have hn2 := mass_nonneg h.prob (slice a K b (nx i) (!t))
  refine ⟨hq,le_rfl,le_rfl,by simpa using hm i,by simpa using hm (nx i),
    mass_nonneg h.prob _,by linarith,mass_nonneg h.prob _,by linarith,?_,?_,?_,?_⟩
  all_goals
    rw [arc,joint_pieces _ _ _ _ _ _ t,← h1,← h2]
    linarith [e t, e (!t)]

theorem core_bound (h : RingModel w A a d) {K : V → Prop} (hc : Core A a K)
    (hq : 0 ≤ q) (hm : ∀ i, q ≤ mass w (part a K i)) : q^2 ≤ distance w A := by
  obtain ⟨b,hb⟩ := distance_attained w A
  have choice (i : I) : ∃ t, 2*mass w (slice a K b i t) ≤ mass w (part a K i) := by
    have he := slice_sum w a K b i true
    change mass w (slice a K b i true) + mass w (slice a K b i false) = _ at he
    by_cases ht : 2*mass w (slice a K b i true) ≤ mass w (part a K i)
    · exact ⟨true,ht⟩
    · exact ⟨false,by linarith⟩
  choose t ht using choice
  obtain ⟨i,hi⟩ := odd_conflict t
  have hnext := ht (nx i)
  rw [← hi] at hnext
  have hc' := (conflict_bound (core_block h hc hq hm b i (t i)) (ht i) hnext).1
  have hprev := flip (core_block h hc hq hm b (pv i) (t i))
  rw [nx_pv] at hprev
  have hleft := minority_bound hprev (ht i)
  have hright := minority_bound (core_block h hc hq hm b (nx i) (t i)) hnext
  rw [← hb,loss_eq h,around _ i]
  linarith [arc_nonneg h b (nx (nx i)),arc_nonneg h b (pv (pv i)),
    mul_le_mul_of_nonneg_left (hm i) hq]

end
end OddCut
