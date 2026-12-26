import Sensors

noncomputable section
namespace Preview
variable {ι : Type*} [Fintype ι]

/-- A downward closed, midpoint-convex acceptance region in the nonnegative cone. -/
structure Criterion (ι : Type*) where
  accepts : (ι → ℝ) → Prop
  smaller : ∀ {x y}, (0 : ι → ℝ) ≤ x → x ≤ y → accepts y → accepts x
  average : ∀ {x y}, accepts x → accepts y → accepts (fun i => (x i + y i)/2)

def target (j : ι) (t : ℝ) : Criterion ι where
  accepts x := x j ≤ t
  smaller := fun _ h hy => (h j).trans hy
  average := by
    intro x y hx hy
    dsimp
    linarith

def total (p : ι → ℝ) (hp : 0 ≤ p) (t : ℝ) : Criterion ι where
  accepts x := (∑ i, p i * x i) ≤ t
  smaller := fun _ h hy => (Finset.sum_le_sum
    (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i))).trans hy
  average := by
    intro x y hx hy
    simp only [div_eq_mul_inv, ← mul_assoc, mul_add, ← Finset.sum_mul,Finset.sum_add_distrib]
    linarith

namespace Net
variable (G : Net ι)
variable [DecidableEq ι] (D : Data ι)

def possible (k : ℕ) (C : Criterion ι) :=
  ∃ A, Reads k A ∧ ∀ f y, D.valid f y → C.accepts (G.err D A f y)

theorem pair_bound {A : (ι → ℝ) → ι → ℝ} (S : Finset ι) (y : ι → ℝ)
    (he : A y = A (-y)) :
    G.val D S ≤ fun i =>
      (G.err D A (D.rad S) y i + G.err D A (-D.rad S) (-y) i)/2 := by
  intro i
  simp only [val,err,he,G.reflect D.half,G.positive D.half (D.rad_nonneg S),Pi.neg_apply]
  linarith only [neg_le_abs (A (-y) i - G.sol 0 D.W (D.rad S) i),
    le_abs_self (A (-y) i - -G.sol 0 D.W (D.rad S) i)]

/-- A decision tree cannot beat the best fixed design, simultaneously for
every downward midpoint-convex acceptance criterion. -/
theorem minimax (k : ℕ) (C : Criterion ι) :
    G.possible D k C ↔ ∃ S : Finset ι, S.card ≤ k ∧ C.accepts (G.val D S) := by
  constructor
  · rintro ⟨A,ht,hs⟩
    obtain ⟨S,hS,he⟩ := zero_path ht
    obtain ⟨y,hy,hf,hg⟩ := D.indistinguishable S
    have heq : A y = A (-y) := (he y hy).trans (he (-y)
      (fun i hi => by simp [hy i hi])).symm
    refine ⟨S,hS,C.smaller (G.lower D.half (D.rad S)) (G.pair_bound D S y heq) ?_⟩
    exact C.average (hs _ _ hf) (hs _ _ hg)
  · rintro ⟨S,hS,hc⟩
    exact ⟨G.midpoint D S,simulation hS (G.fixed D S),fun _ _ hf =>
      C.smaller (fun _ => abs_nonneg _) (G.achieves D S hf) hc⟩

theorem optimum (j : ι) (k : ℕ) :
    ∃ S : Finset ι, S.card ≤ k ∧ Reads k (G.midpoint D S) ∧
      (∀ f y, D.valid f y → G.err D (G.midpoint D S) f y j ≤ G.val D S j) ∧
      ∀ t, G.possible D k (target j t) ↔ G.val D S j ≤ t := by
  let B := (Finset.univ : Finset (Finset ι)).filter fun S => S.card ≤ k
  have hB (S : Finset ι) : S ∈ B ↔ S.card ≤ k := by simp [B]
  obtain ⟨S,hS,hs⟩ := B.exists_min_image (fun S => G.val D S j) ⟨∅,by simp [B]⟩
  have hk := (hB S).mp hS
  refine ⟨S,hk,simulation hk (G.fixed D S),fun _ _ h => G.achieves D S h j,?_⟩
  intro t
  rw [G.minimax]
  exact ⟨fun ⟨T,ht,h⟩ => (hs T ((hB T).mpr ht)).trans h,fun h => ⟨S,hk,h⟩⟩

end Net
end Preview
