import Optimal

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J]

variable {A B : Tech J} {c q : J → ℝ} {d : ℝ}

variable {I : Type} [Fintype I] {δ η : I → ℝ} {X Q : I → J → ℝ} {g : J → ℝ}

def Discounts (δ : I → ℝ) : Prop := ∀ i, Patient (δ i)

def Shadows (A : Tech J) (c : J → ℝ) (δ : I → ℝ) (Q : I → J → ℝ) : Prop :=
  ∀ i, Resolves A c (δ i) (Q i)

def reserve (X : I → J → ℝ) (j : J) := 1 - ∑ i, X i j

def Feasible (X : I → J → ℝ) : Prop :=
  (∀ i, Positive (X i)) ∧ Positive (reserve X)

/-- The opponents consume exactly the complement of this amount. -/
def opportunity (X : I → J → ℝ) (i : I) := reserve X + X i

def Nash (A : Tech J) (g c : J → ℝ) (δ : I → ℝ) (X : I → J → ℝ) : Prop :=
  Feasible X ∧ ∀ i, Optimal A g (opportunity X i) c (δ i) (X i)

def Prices (X : I → J → ℝ) (c : J → ℝ) (Q : I → J → ℝ) : Prop :=
  ∀ i j, (Q i j - c j) * X i j = c j * reserve X j

def observed (X : I → J → ℝ) (c : J → ℝ) (i : I) (j : J) :=
  c j + c j * reserve X j / X i j

def odds (c : J → ℝ) (Q : I → J → ℝ) (i : I) (j : J) := c j / (Q i j - c j)

def residual (c : J → ℝ) (Q : I → J → ℝ) (j : J) := 1 / (1 + ∑ i, odds c Q i j)

def policy (c : J → ℝ) (Q : I → J → ℝ) (i : I) (j : J) :=
  odds c Q i j * residual c Q j

omit [Fintype J] in
theorem opportunity_eq [DecidableEq I] (X : I → J → ℝ) (i : I) (j : J) :
    opportunity X i j = 1 - ∑ a ∈ univ.erase i, X a j := by
  simp only [opportunity, Pi.add_apply, reserve]
  rw [← add_sum_erase univ (fun a => X a j) (mem_univ i)]
  ring

omit [Fintype J] in
theorem feasible_inside (hx : Feasible X) (i : I) : Inside (opportunity X i) (X i) := by
  exact ⟨hx.1 i, by simpa [opportunity] using hx.2⟩

omit [Fintype J] in
theorem prices_iff (hx : Feasible X) : Prices X c Q ↔ observed X c = Q := by
  constructor
  · intro hp
    ext i j
    unfold observed
    rw [← hp i j, mul_div_cancel_right₀ _ (hx.1 i j).ne']
    ring
  · rintro rfl i j
    simp [observed, (hx.1 i j).ne']

variable [Nonempty J]

omit [Fintype I] in
theorem shadows_exist (hA : Interior A) (c : J → ℝ) (hδ : Discounts δ) :
    ∃ Q, Shadows A c δ Q := by
  choose Q hQ using fun i => shadow_exists hA c (hδ i)
  exact ⟨Q, hQ⟩

theorem nash_prices (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (hQ : Shadows A c δ Q) : Nash A g c δ X ↔ Feasible X ∧ Prices X c Q := by
  have e (i : I) : Euler (opportunity X i) c (Q i) (X i) ↔
      ∀ j, (Q i j - c j) * X i j = c j * reserve X j := by
    simp [Euler, opportunity]
  exact and_congr_right fun hx => forall_congr' fun i =>
    (optimal_iff hA hc (hδ i) (hQ i) (feasible_inside hx i)).trans (e i)

theorem nash_observed (hA : Interior A) (hc : Positive c) (hδ : Discounts δ) :
    Nash A g c δ X ↔ Feasible X ∧ Shadows A c δ (observed X c) := by
  obtain ⟨Q,hQ⟩ := shadows_exist hA c hδ
  rw [nash_prices hA hc hδ hQ]
  refine and_congr_right fun hx => ?_
  rw [prices_iff hx]
  exact ⟨fun h => h.symm ▸ hQ, fun h => funext fun i => shadow_unique hA (hδ i) (h i) (hQ i)⟩

end Commons
