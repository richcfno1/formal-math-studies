import Pooling

/-! Euclidean supports and the observed perturbed proximal iteration. -/

namespace Prox
noncomputable section

variable {ι : Type} [Fintype ι]

def dot (u v : ι → ℝ) := ∑ i, u i * v i
def sq (u : ι → ℝ) := ∑ i, u i ^ 2

theorem sq_nn (u : ι → ℝ) : 0 ≤ sq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_zero {u : ι → ℝ} (h : sq u = 0) (i : ι) : u i = 0 := by
  have ht : u i ^ 2 ≤ sq u := Finset.single_le_sum (f := fun j => u j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (ht.trans_eq h) (sq_nonneg _))

def Plane (F : (ι → ℝ) → ℝ) (x g : ι → ℝ) (k : ℝ) :=
  ∀ y : ι → ℝ, k + dot g (y - x) ≤ F y

def Supports (F : (ι → ℝ) → ℝ) (x g : ι → ℝ) := Plane F x g (F x)

def ConvexObjective (F : (ι → ℝ) → ℝ) :=
  ∀ (x y : ι → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
    F (fun i => (1 - t) * x i + t * y i) ≤ (1 - t) * F x + t * F y

def Minimum (F : (ι → ℝ) → ℝ) (x : ι → ℝ) := ∀ y, F x ≤ F y

theorem supported_convex (F : (ι → ℝ) → ℝ) (h : ∀ x, ∃ g, Supports F x g) :
    ConvexObjective F := by
  intro x y t ht hu
  let z := fun i => (1 - t) * x i + t * y i
  obtain ⟨g, hg⟩ := h z
  have he : (1 - t) * dot g (x - z) + t * dot g (y - z) = 0 := by
    rw [dot, dot, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    simp only [Pi.sub_apply, z]
    ring
  change F z ≤ _
  linarith only [he, mul_le_mul_of_nonneg_left (hg x) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (hg y) ht]

def shock (a : ℝ) (x y g : ι → ℝ) := fun i => y i - x i + a * g i

/-- Quadratic proximal comparison with arbitrary competing points. -/
def Proximal (F : (ι → ℝ) → ℝ) (a : ℝ) (v y : ι → ℝ) :=
  ∀ z, 2 * a * F y + sq (y - v) ≤ 2 * a * F z + sq (z - v)

theorem prox_identity (F : (ι → ℝ) → ℝ) (a : ℝ) (x y z g : ι → ℝ) :
    let v := x + shock a x y g
    (2 * a * F z + sq (z - v)) - (2 * a * F y + sq (y - v)) =
      2 * a * (F z - F y - dot g (z - y)) + sq (z - y) := by
  dsimp only
  have he : sq (z - (x + shock a x y g)) - sq (y - (x + shock a x y g)) =
      sq (z - y) - (2 * a) * dot g (z - y) := by
    simp only [sq, dot, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Pi.sub_apply, shock]
    ring
  linarith only [he]

theorem proximal_iff (F : (ι → ℝ) → ℝ) (hf : ConvexObjective F)
    (a : ℝ) (ha : 0 < a) (x y g : ι → ℝ) :
    Proximal F a (x + shock a x y g) y ↔ Supports F y g := by
  constructor
  · intro hp z
    let d := F z - F y - dot g (z - y)
    suffices 0 ≤ d by dsimp only [d] at this; linarith
    by_contra! hn
    let t := min 1 (-a * d / (sq (z - y) + 1))
    have hs := sq_nn (z - y)
    have hd : 0 < sq (z - y) + 1 := by linarith
    have ht : 0 < t := lt_min zero_lt_one (div_pos (by nlinarith) hd)
    have hl : t * (sq (z - y) + 1) ≤ -a * d := (le_div_iff₀ hd).mp (min_le_right _ _)
    let w := fun i => (1 - t) * y i + t * z i
    have hw : dot g (w - y) = t * dot g (z - y) := by
      rw [dot, dot, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply, w]; ring
    have hw' : sq (w - y) = t ^ 2 * sq (z - y) := by
      rw [sq, sq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply, w]; ring
    have hw'' : F w ≤ (1 - t) * F y + t * F z := hf y z t ht.le (min_le_left _ _)
    have hi := prox_identity F a x y w g
    simp only [hw, hw'] at hi
    have hh : 0 ≤ 2 * a * d + t * sq (z - y) := by
      apply le_of_mul_le_mul_left _ ht
      unfold d
      linarith only [hi, hp w, mul_le_mul_of_nonneg_left hw'' ha.le]
    nlinarith only [hh, hl, ht, ha, hn]
  · intro hg z
    have h : 0 ≤ F z - F y - dot g (z - y) := by linarith [hg z]
    linarith only [prox_identity F a x y z g, sq_nn (z - y), mul_nonneg ha.le h]

structure Move (ι : Type) where
  y : ι → ℝ
  g : ι → ℝ

/-- A trace lists each candidate point and an actual supporting slope.
The displacement of the proximal input is determined by those data. -/
def Run (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : List Request → List (Move ι) → Prop
  | [], [] => True
  | u :: L, w :: M => Supports F w.y w.g ∧
      sq (shock u.a x w.y w.g) ≤ u.radius ^ 2 ∧ Run F w.y L M
  | _, _ => False

def finish (x : ι → ℝ) : List (Move ι) → (ι → ℝ)
  | [] => x
  | w :: M => finish w.y M

theorem plane_contact {F : (ι → ℝ) → ℝ} {x g : ι → ℝ} {k : ℝ}
    (h : Plane F x g k) : k ≤ F x := by
  simpa [dot] using h x

theorem minimum_support {F : (ι → ℝ) → ℝ} {x : ι → ℝ} (h : Minimum F x) :
    Supports F x 0 := by
  intro y
  simpa [dot] using h y

end
end Prox
