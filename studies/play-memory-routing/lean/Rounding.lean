import Quadrature

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Grid

open Clock
variable {S : Finset ℝ} (A : Rule S 0 1)

theorem absolute {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    ∑ t ∈ A.nodes, A.wt t * |snap t y - snap t x| = |y-x| := by
  rcases le_total x y with h|h
  · have he (t : ℝ) : |snap t y - snap t x| = snap t y - snap t x :=
      abs_of_nonneg (sub_nonneg.mpr (monotone t h))
    simp only [he,mul_sub,Finset.sum_sub_distrib,moment A hx,moment A hy,
      abs_of_nonneg (sub_nonneg.mpr h)]
  have he (t : ℝ) : |snap t y - snap t x| = snap t x - snap t y := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (monotone t h))]
  rw [abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr h)]
  simp only [he,mul_sub,Finset.sum_sub_distrib,moment A hx,moment A hy]

theorem mean_travel {x : ℝ} (hx : x ∈ S) {w : List ℝ} (hw : ∀ z ∈ w, z ∈ S) :
    ∑ t ∈ A.nodes, A.wt t * travel (snap t x) (w.map (snap t)) = travel x w := by
  induction w generalizing x with
  | nil => simp [travel_nil]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.forall_mem_cons.mp hw
    simp only [List.map_cons,travel_cons,mul_add,Finset.sum_add_distrib,
      absolute A hx ha,ih ha hw]

/-- Integer problem data. The discrimination coefficients and penalty are free. -/
structure Setup (ι : Type*) where
  R : Bank ι
  p : ι → ℝ
  x : ℝ
  l : ι → ℝ
  u : ι → ℝ
  a : ℤ
  b : ℤ
  cs : List Slot
  hr : ∀ i, whole (R.r i)
  hp : ∀ i, whole (p i)
  hx : whole x
  hl : ∀ i, whole (l i)
  hu : ∀ i, whole (u i)
  hc : lattice cs

namespace Setup
variable (D : Setup ι) {w : List ℝ}

def ok (w : List ℝ) :=
  Legal D.x D.cs w ∧ (∀ z ∈ w, D.a ≤ z ∧ z ≤ D.b) ∧
  D.l ≤ D.R.run D.p w ∧ D.R.run D.p w ≤ D.u

theorem rounded {t : ℝ} (ht : 0 < t) (hw : D.ok w) : D.ok (w.map (snap t)) := by
  obtain ⟨h,hb,hl,hu⟩ := hw
  refine ⟨by simpa only [fixed ht D.hx] using legal D.hc h t,?_,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    have ha := monotone t (hb y hy).1
    have hc := monotone t (hb y hy).2
    rw [fixed ht (show whole (D.a:ℝ) from ⟨_,rfl⟩)] at ha
    rw [fixed ht (show whole (D.b:ℝ) from ⟨_,rfl⟩)] at hc
    exact ⟨ha,hc⟩
  · intro i
    rw [run D.R D.hr ht D.p D.hp]
    exact (fixed ht (D.hl i)).ge.trans (monotone t (hl i))
  intro i
  rw [run D.R D.hr ht D.p D.hp]
  exact (monotone t (hu i)).trans (fixed ht (D.hu i)).le

variable [Fintype ι]

def score (g : ι → ℝ) (c : ℝ) (w : List ℝ) : ℝ :=
  (∑ i, g i * D.R.run D.p w i) - c * travel D.x w

theorem mean_score (g : ι → ℝ) (c : ℝ) (hx : D.x ∈ S)
    (hw : ∀ z ∈ w, z ∈ S) (hp : ∀ i, D.R.run D.p w i ∈ S) :
    ∑ t ∈ A.nodes, A.wt t * D.score g c (w.map (snap t)) = D.score g c w := by
  simp only [score,mul_sub,Finset.sum_sub_distrib]
  congr 1
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← moment A (hp i),Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by
      rw [run D.R D.hr (A.live t ht).1 D.p D.hp]
      ring
  rw [← mean_travel A hx hw,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t ht => by rw [fixed (A.live t ht).1 D.hx]; ring

end Setup

end Grid
end Memory
