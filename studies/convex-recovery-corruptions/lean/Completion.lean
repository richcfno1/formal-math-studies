import Envelope

/-! Simultaneously constrain every sensor to an interval. A finite
criterion and a greatest completion give an exact uniform repair test. -/

namespace Recovery
open Finset
noncomputable section

variable {s d e b : Finset ℕ} {m n h k i j u v : ℕ}
variable {x δ y : ℕ → ℝ} {f g : ℝ → ℝ} {R t a z : ℝ}

variable {q w : ℕ} {τ r : ℝ}

variable {l c : ℕ → ℝ}

theorem Plan.of_bounds (b : Blocks m h q w) (hτ : Spacing m τ)
    (hr : radius h q w τ ≤ R)
    (hlo : ∀ i < m, mirror m (design m h τ R) i ≤ x i)
    (hhi : ∀ i < m, x i ≤ design m h τ R i)
    (hinc : ∀ i < m, ∀ j < m, x i ≤ x j + fee h τ R i j) :
    Plan m h τ R x := by
  obtain ⟨hg,hs,hl⟩ := construct b hτ hr
  have hm := b.size
  have hy := (Plan.swap ⟨hg,hs,hl⟩ hm.2 hm.1)
  have hsep : Separated m x τ := by
    intro i j hij hj
    have hc : count h i j = 0 := Nat.eq_zero_of_le_zero ((count_le hm.1).mpr (by omega))
    have hh := hinc i (by omega) j hj
    rw [fee,hc,Nat.cast_zero] at hh
    linarith
  refine ⟨⟨?_,?_⟩,hsep,⟨?_,?_,?_⟩⟩
  · intro i hi
    exact ⟨(hy.grid.sites i hi).1.trans (hlo i (mem_range.mp hi)),
      (hhi i (mem_range.mp hi)).trans (hg.sites i hi).2⟩
  · intro i j hij hj
    exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))
      hτ.nonneg).trans (hsep hij hj))
  · exact (hhi _ (by omega)).trans hl.first
  · linarith [hy.layout.last,hlo (m-h) (by omega)]
  intro i hi
  have hc : count h (i+h) i = 1 := by
    have hc1 : count h (i+h) i ≤ 1 := (count_le hm.1).mpr (by simp)
    have hc2 : ¬ count h (i+h) i ≤ 0 := by rw [count_le hm.1];omega
    omega
  have hh := hinc _ hi i (by omega)
  rw [fee,hc,Nat.cast_add,Nat.cast_one,jump] at hh
  linarith

def BoxTest (m h : ℕ) (τ R : ℝ) (l c : ℕ → ℝ) : Prop :=
  (∀ i < m, mirror m (design m h τ R) i ≤ c i) ∧
  (∀ i < m, l i ≤ design m h τ R i) ∧
  ∀ i < m, ∀ j < m, l i ≤ c j + fee h τ R i j

def roof (m h : ℕ) (τ R : ℝ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  if hn : 0 < m then (range m).inf' (nonempty_range_iff.mpr hn.ne')
    (fun j => min (c j) (design m h τ R j) + fee h τ R i j) else 0

theorem roof_le (hj : j < m) :
    roof m h τ R c i ≤ min (c j) (design m h τ R j) + fee h τ R i j := by
  rw [roof,dite_eq_left (by omega : 0 < m)]
  exact inf'_le _ (mem_range.mpr hj)

theorem le_roof (hm : 0 < m) (hh : ∀ j < m, z ≤ min (c j) (design m h τ R j) + fee h τ R i j) :
    z ≤ roof m h τ R c i := by
  rw [roof,dite_eq_left hm]
  exact le_inf' _ _ fun _ hj => hh _ (mem_range.mp hj)

theorem Plan.le_roof (b : Blocks m h q w) (hτ : Spacing m τ) (p : Plan m h τ R x)
    (hc : ∀ i < m, x i ≤ c i) (hi : i < m) : x i ≤ roof m h τ R c i := by
  apply Recovery.le_roof (by omega)
  intro j hj
  exact (p.increment b hτ hi hj).trans
    (add_le_add_left (le_min (hc j hj) (p.upper b.size.2 b.size.1 hj)) _)

theorem BoxTest.completion (b : Blocks m h q w) (hτ : Spacing m τ)
    (hr : radius h q w τ ≤ R) (ht : BoxTest m h τ R l c) :
    Plan m h τ R (roof m h τ R c) ∧
    ∀ i < m, l i ≤ roof m h τ R c i ∧ roof m h τ R c i ≤ c i := by
  obtain ⟨hg,hs,hl⟩ := construct b hτ hr
  have p : Plan m h τ R (design m h τ R) := ⟨hg,hs,hl⟩
  have pm := p.swap b.size.2 b.size.1
  have hB : 0 ≤ jump h τ R := sub_nonneg.mpr ((radius_iff b.pos).mp hr).2.1
  have bound (i : ℕ) (hi : i < m) : roof m h τ R c i ≤ min (c i) (design m h τ R i) :=
    by simpa [fee_zero b.size.1] using (roof_le (h:=h) (τ:=τ) (R:=R) (c:=c) (i:=i) hi)
  constructor
  · apply Plan.of_bounds b hτ hr
    · exact fun _ hi => pm.le_roof b hτ ht.1 hi
    · exact fun i hi => (bound i hi).trans (min_le_right _ _)
    intro i hi j _
    rw [← sub_le_iff_le_add]
    apply le_roof (by omega)
    intro k hk
    linarith [roof_le (h:=h) (τ:=τ) (R:=R) (c:=c) (i:=i) hk,
      fee_triangle (i:=i) (j:=k) (k:=j) b.size.1 hB]
  intro i hi
  refine ⟨le_roof (by omega) ?_,(bound i hi).trans (min_le_left _ _)⟩
  intro j hj
  rw [← min_add_add_right]
  exact le_min (ht.2.2 i hi j hj) ((ht.2.1 i hi).trans (p.increment b hτ hi hj))

def Within (m : ℕ) (x l c : ℕ → ℝ) := ∀ i < m, l i ≤ x i ∧ x i ≤ c i

theorem completion_iff (b : Blocks m h q w) (hτ : Spacing m τ) :
    (∃ x, Plan m h τ R x ∧ Within m x l c) ↔
    radius h q w τ ≤ R ∧ BoxTest m h τ R l c := by
  constructor
  · rintro ⟨x,p,hx⟩
    refine ⟨lower b p.sep p.grid hτ p.layout,?_,?_,?_⟩
    · exact fun i hi => (p.lower b.size.2 b.size.1 hi).trans (hx i hi).2
    · exact fun i hi => (hx i hi).1.trans (p.upper b.size.2 b.size.1 hi)
    intro i hi j hj
    linarith [p.increment b hτ hi hj,(hx i hi).1,(hx j hj).2]
  rintro ⟨hr,ht⟩
  exact ⟨_,ht.completion b hτ hr⟩

end
end Recovery
