import Envelope
import Information

noncomputable section
namespace Preview
variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]

/-- The input box and the deterministic error bounds of the sensors. -/
structure Data (ι : Type*) where
  a : ι → ℝ
  d : ι → ℝ
  W : ι → ℝ
  base : 0 ≤ a
  noise : 0 ≤ d
  half : 0 ≤ W

namespace Data
variable (D : Data ι) (S : Finset ι)

def valid (f y : ι → ℝ) : Prop :=
  ∀ i, |f i| ≤ D.a i ∧ |y i - f i| ≤ D.d i

def rad (i : ι) := if i ∈ S then min (D.a i) (D.d i) else D.a i

def lo (y : ι → ℝ) (i : ι) :=
  if i ∈ S then max (-D.a i) (y i - D.d i) else -D.a i

def hi (y : ι → ℝ) (i : ι) :=
  if i ∈ S then min (D.a i) (y i + D.d i) else D.a i

omit [Fintype ι] in
theorem rad_nonneg : 0 ≤ D.rad S := by
  intro i
  unfold rad
  split
  · exact le_min (D.base i) (D.noise i)
  · exact D.base i

omit [Fintype ι] in
theorem inside {f y : ι → ℝ} (h : D.valid f y) : D.lo S y ≤ f ∧ f ≤ D.hi S y := by
  constructor <;> intro i <;> obtain ⟨ha,hb⟩ := h i <;>
    rw [abs_le] at ha hb <;> simp only [lo,hi] <;> split
  · exact max_le ha.1 (by linarith)
  · exact ha.1
  · exact le_min ha.2 (by linarith)
  · exact ha.2

omit [Fintype ι] in
theorem span (y : ι → ℝ) : D.hi S y - D.lo S y ≤ D.rad S + D.rad S := by
  intro i
  simp only [Pi.sub_apply,Pi.add_apply,lo,hi,rad]
  split
  · rcases le_total (D.a i) (D.d i) with h | h
    · rw [min_eq_left h]
      linarith [min_le_left (D.a i) (y i + D.d i),le_max_left (-D.a i) (y i - D.d i)]
    · rw [min_eq_right h]
      linarith [min_le_right (D.a i) (y i + D.d i),le_max_right (-D.a i) (y i - D.d i)]
  · linarith

omit [Fintype ι] in
theorem indistinguishable : ∃ y : ι → ℝ, (∀ i ∈ S, y i = 0) ∧
    D.valid (D.rad S) y ∧ D.valid (-D.rad S) (-y) := by
  let z := fun i => if i ∈ S then (0:ℝ) else D.a i
  have hv : D.valid (D.rad S) z := by
    intro i
    rw [abs_of_nonneg (D.rad_nonneg S i)]
    by_cases hi : i ∈ S
    · simp [rad,z,hi,abs_of_nonneg (le_min (D.base i) (D.noise i) :
        (0:ℝ) ≤ min (D.a i) (D.d i))]
    · simp [rad,z,hi,show 0 ≤ D.d i from D.noise i]
  refine ⟨z,fun i hi => by simp [z,hi],hv,?_⟩
  intro i
  simpa only [Pi.neg_apply,neg_sub_neg,abs_neg,abs_sub_comm] using hv i

end Data

namespace Net
variable (G : Net ι)
variable (D : Data ι)

def val (S : Finset ι) := G.sol 0 D.W (D.rad S)

def midpoint (S : Finset ι) (y : ι → ℝ) (i : ι) :=
  (G.sol (-D.W) D.W (D.lo S y) i + G.sol (-D.W) D.W (D.hi S y) i) / 2

def err (A : (ι → ℝ) → ι → ℝ) (f y : ι → ℝ) (i : ι) :=
  |A y i - G.sol (-D.W) D.W f i|

theorem fixed (S : Finset ι) : Uses S (G.midpoint D S) := by
  intro y z hy
  have hl : D.lo S y = D.lo S z := by
    ext i
    by_cases hi : i ∈ S
    · simp [Data.lo,hi,hy i hi]
    · simp [Data.lo,hi]
  have hu : D.hi S y = D.hi S z := by
    ext i
    by_cases hi : i ∈ S
    · simp [Data.hi,hi,hy i hi]
    · simp [Data.hi,hi]
  ext i
  simp only [midpoint,hl,hu]

theorem achieves (S : Finset ι) {f y : ι → ℝ} (h : D.valid f y) :
    G.err D (G.midpoint D S) f y ≤ G.val D S := by
  obtain ⟨hl,hu⟩ := D.inside S h
  have hw := symmetric D.half
  have hd := G.envelope hw (D.span S y)
  rw [G.twice D.half] at hd
  intro i
  have he := hd i
  simp only [Pi.sub_apply,Pi.add_apply] at he
  unfold err midpoint val
  rw [abs_le]
  constructor <;> linarith only [he,G.ordered hw hl i,G.ordered hw hu i]

end Net
end Preview
