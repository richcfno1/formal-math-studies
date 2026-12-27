import Completion

/-! Sharp uniform perturbation bounds, first for a single prescribed
vector and then simultaneously over the entire feasible region. -/

namespace Recovery
open Finset
noncomputable section

variable {s d e b : Finset ℕ} {m n h k i j u v : ℕ}
variable {x δ y : ℕ → ℝ} {f g : ℝ → ℝ} {R t a z : ℝ}

variable {q w : ℕ} {τ r : ℝ}

variable {ε T : ℝ}

def Repair (m h : ℕ) (τ R : ℝ) (y : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ x, Plan m h τ R x ∧ ∀ i < m, |y i - x i| ≤ ε

theorem repair_iff (b : Blocks m h q w) (hτ : Spacing m τ) :
    Repair m h τ R y ε ↔ radius h q w τ ≤ R ∧
    (∀ i < m, mirror m (design m h τ R) i - y i ≤ ε) ∧
    (∀ i < m, y i - design m h τ R i ≤ ε) ∧
    ∀ i < m, ∀ j < m, y i-y j-fee h τ R i j ≤ 2*ε := by
  let l := fun i => y i - ε
  let c := fun i => y i + ε
  have h0 : Repair m h τ R y ε ↔ (∃ x, Plan m h τ R x ∧ Within m x l c) := by
    unfold Repair Within l c
    apply exists_congr
    intro x
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => ?_
    rw [abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  rw [h0,completion_iff b hτ]
  unfold BoxTest l c
  refine and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
  · exact forall_congr' fun _ => forall_congr' fun _ => by constructor <;> intro h <;> linarith
  · exact forall_congr' fun _ => forall_congr' fun _ => by constructor <;> intro h <;> linarith
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => by constructor <;> intro h <;> linarith

def spread (m h : ℕ) (τ R : ℝ) (i j : ℕ) :=
  min (fee h τ R i j) (design m h τ R i - mirror m (design m h τ R) j)

def anchored (m h : ℕ) (τ R : ℝ) (j i : ℕ) :=
  min (design m h τ R i) (mirror m (design m h τ R) j + fee h τ R i j)

theorem design_plan (b : Blocks m h q w) (hτ : Spacing m τ) (hr : radius h q w τ ≤ R) :
    Plan m h τ R (design m h τ R) :=
  let h := construct b hτ hr
  ⟨h.1,h.2.1,h.2.2⟩

theorem anchored_plan (b : Blocks m h q w) (hτ : Spacing m τ) (hr : radius h q w τ ≤ R)
    (hj : j < m) : Plan m h τ R (anchored m h τ R j) := by
  have p := design_plan b hτ hr
  have pm := p.swap b.size.2 b.size.1
  have hB : 0 ≤ jump h τ R := sub_nonneg.mpr ((radius_iff b.pos).mp hr).2.1
  apply Plan.of_bounds b hτ hr
  · exact fun i hi => le_min (p.lower b.size.2 b.size.1 hi) (pm.increment b hτ hi hj)
  · exact fun i _ => min_le_left _ _
  intro i hi k hk
  rw [anchored,anchored,← min_add_add_right]
  refine le_min ((min_le_left _ _).trans (p.increment b hτ hi hk))
    ((min_le_right _ _).trans ?_)
  linarith [fee_triangle (i:=i) (j:=j) (k:=k) b.size.1 hB]

theorem spread_at (b : Blocks m h q w) (hτ : Spacing m τ) (hr : radius h q w τ ≤ R)
    (hj : j < m) : anchored m h τ R j i - anchored m h τ R j j = spread m h τ R i j := by
  have hu := (design_plan b hτ hr).lower b.size.2 b.size.1 hj
  rw [anchored,anchored,fee_zero b.size.1,add_zero,min_eq_right hu,spread]
  rcases le_total (design m h τ R i) (mirror m (design m h τ R) j+fee h τ R i j) with h|h
  · rw [min_eq_left h,min_eq_right (by linarith)]
  rw [min_eq_right h,min_eq_left (by linarith)]
  ring

theorem Plan.spread (b : Blocks m h q w) (hτ : Spacing m τ) (p : Plan m h τ R x)
    (hi : i < m) (hj : j < m) : x i - x j ≤ Recovery.spread m h τ R i j := by
  exact le_min (by linarith [p.increment b hτ hi hj])
    (sub_le_sub (p.upper b.size.2 b.size.1 hi) (p.lower b.size.2 b.size.1 hj))

def Near (m h : ℕ) (τ R T ε : ℝ) : Prop :=
  ∀ x, Plan m h τ R x → Repair m h τ T x ε

theorem near_iff (b : Blocks m h q w) (hτ : Spacing m τ) (hr : radius h q w τ ≤ R)
    (ht : radius h q w τ ≤ T) : Near m h τ R T ε ↔
    (∀ i < m, design m h τ R i - design m h τ T i ≤ ε) ∧
    ∀ i < m, ∀ j < m, spread m h τ R i j - fee h τ T i j ≤ 2*ε := by
  constructor
  · intro hn
    refine ⟨((repair_iff b hτ).mp (hn _ (design_plan b hτ hr))).2.2.1,?_⟩
    intro i hi j hj
    rw [← spread_at b hτ hr hj]
    exact ((repair_iff b hτ).mp (hn _ (anchored_plan b hτ hr hj))).2.2.2 i hi j hj
  rintro ⟨h1,h2⟩ x p
  refine (repair_iff b hτ).mpr ⟨ht,?_,?_,?_⟩
  · intro i hi
    have h3 := p.lower b.size.2 b.size.1 hi
    unfold mirror at h3 ⊢
    linarith [h1 (m-1-i) (by omega)]
  · intro i hi
    linarith [h1 i hi,p.upper b.size.2 b.size.1 hi]
  intro i hi j hj
  linarith [p.spread b hτ hi hj,h2 i hi j hj]

end
end Recovery
