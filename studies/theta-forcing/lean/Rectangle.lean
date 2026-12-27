import ThetaFold
import TreeEntropy

/-! Three positive corners of a support rectangle force the fourth. When every
positive entry has the same size, this makes neighbors indistinguishable. -/

namespace Theta
noncomputable section

variable {V : Type}

def Rectangular (W : Host V) :=
  ∀ x u y v, 0 < W.w x u → 0 < W.w y u → 0 < W.w y v → 0 < W.w x v

theorem rectangle_rows (W : Host V) (b : ℝ) (hb : 0 < b)
    (h : ∀ x y, W.w x y = 0 ∨ W.w x y = b) (hrct : Rectangular W)
    {x z u : V} (hz : 0 < W.w x z) (hu : 0 < W.w x u) : W.w z = W.w u := by
  rw [W.symm] at hz hu
  funext v
  rcases h z v with h₀ | h₁ <;> rcases h u v with h₂ | h₃
  · exact h₀.trans h₂.symm
  · exact False.elim ((hrct z x u v hz hu (h₃.symm ▸ hb)).ne h₀.symm)
  · exact False.elim ((hrct u x z v hu hz (h₁.symm ▸ hb)).ne h₂.symm)
  · exact h₁.trans h₃.symm

variable [Fintype V]

theorem rectangle_neighbor (W : Host V) (hr : ∀ x, deg W x = p W) (hp : 0 < p W) (x : V) :
    ∃ u, 0 < W.w x u := by
  by_contra h
  have hz : ∀ u, W.w x u = 0 := fun u =>
    le_antisymm (le_of_not_gt (fun hu => h ⟨u, hu⟩)) (W.lo x u)
  rw [← hr x, deg, avg] at hp
  simp [hz] at hp

theorem path_eq_of_row (W : Host V) {z u : V} (hu : W.w z = W.w u) (k : ℕ) (y : V) :
    path W k z y = path W k u y := by
  cases k with
  | zero => exact congrFun hu y
  | succ k => simp only [path, walk, step, hu]

/-- After one step out of x the choice of its neighbor does not matter. -/
theorem rectangle_step (W : Host V) (hr : ∀ x, deg W x = p W)
    (b : ℝ) (hb : 0 < b) (h : ∀ x y, W.w x y = 0 ∨ W.w x y = b)
    (hrct : Rectangular W) {x u : V} (hu : 0 < W.w x u) (k : ℕ) (y : V) :
    path W (k + 1) x y = p W * path W k u y := by
  change (avg fun z => W.w x z * path W k z y) = _
  rw [← hr x, deg, ← avg_mul_right]
  apply congrArg avg
  funext z
  rcases (W.lo x z).eq_or_lt with hz | hz
  · rw [← hz, zero_mul, zero_mul]
  · rw [path_eq_of_row W (rectangle_rows W b hb h hrct hz hu)]

theorem rectangle_period (W : Host V) (hr : ∀ x, deg W x = p W) (hp : 0 < p W)
    (c : ℝ) (hc : 0 < c) (h : ∀ x y, W.w x y = 0 ∨ W.w x y = c * p W)
    (hrct : Rectangular W) (k : ℕ) (x y : V) :
    path W (k + 2) x y = p W ^ 2 * path W k x y := by
  obtain ⟨u, hu⟩ := rectangle_neighbor W hr hp x
  have hv : 0 < W.w u x := by rw [W.symm]; exact hu
  rw [rectangle_step W hr _ (mul_pos hc hp) h hrct hu,
    rectangle_step W hr _ (mul_pos hc hp) h hrct hv, sq, mul_assoc]

theorem rectangle_flat (W : Host V) (hr : ∀ x, deg W x = p W) (hp : 0 < p W)
    (c : ℝ) (hc : 0 < c) (h : ∀ x y, W.w x y = 0 ∨ W.w x y = c * p W)
    (hrct : Rectangular W) (k : ℕ) :
    ∀ x y, path W k x y = 0 ∨ path W k x y = c * p W ^ (k + 1) := by
  induction k with
  | zero => simpa only [path, walk, Nat.zero_add, pow_one] using h
  | succ k ih =>
    intro x y
    obtain ⟨u, hu⟩ := rectangle_neighbor W hr hp x
    rw [rectangle_step W hr _ (mul_pos hc hp) h hrct hu]
    rcases ih u y with h₀ | h₁
    · left
      rw [h₀, mul_zero]
    · right
      rw [h₁, pow_succ (p W) (k+1)]
      ring

/-- Each orbit of an involution is either a loop or a two-cycle. This realizes
arbitrary mixtures of the two support types. -/
def involutionHost {U : Type} (σ : U → U) (hσ : Function.Involutive σ) : Host U := by
  classical
  exact {
    w := fun x y => if σ x = y then 1 else 0
    symm := by
      intro x y
      have h : σ x = y ↔ σ y = x := by
        constructor
        · rintro rfl
          exact hσ _
        · rintro rfl
          exact hσ _
      simp only [h]
    lo := by intro x y; split <;> norm_num
    hi := by intro x y; split <;> norm_num
  }

theorem involution_support {U : Type} (σ : U → U) (hσ : Function.Involutive σ) (x y : U) :
    0 < (involutionHost σ hσ).w x y ↔ σ x = y := by
  classical
  simp only [involutionHost]
  split <;> simp_all

theorem involution_rectangle {U : Type} (σ : U → U) (hσ : Function.Involutive σ) :
    Rectangular (involutionHost σ hσ) := by
  intro x u y v
  simp only [involution_support]
  intro hx hy hv
  exact hx.trans (hy.symm.trans hv)

theorem involution_degree (σ : V → V) (hσ : Function.Involutive σ) (x : V) :
    deg (involutionHost σ hσ) x = 1 / (Fintype.card V : ℝ) := by
  classical
  simp [deg, avg, involutionHost]

variable [Nonempty V]

theorem involution_density (σ : V → V) (hσ : Function.Involutive σ) :
    p (involutionHost σ hσ) = 1 / (Fintype.card V : ℝ) := by
  simp only [p, show deg (involutionHost σ hσ) = (fun _ => 1 / (Fintype.card V : ℝ))
    from funext (involution_degree σ hσ), avg_const]

theorem involution_flat (σ : V → V) (hσ : Function.Involutive σ) (k : ℕ) :
    ∀ x y, path (involutionHost σ hσ) k x y = 0 ∨
      path (involutionHost σ hσ) k x y =
        (Fintype.card V : ℝ) * p (involutionHost σ hσ) ^ (k + 1) := by
  classical
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply rectangle_flat _ _ _ _ hn _ (involution_rectangle σ hσ) k
  · intro x
    rw [involution_degree, involution_density]
  · rw [involution_density]
    positivity
  · intro x y
    rw [involution_density, mul_div_cancel₀ _ hn.ne']
    simp only [involutionHost]
    split <;> simp

/-- Taking b=true yields diagonal support. Taking b=false exchanges the two
classes and gives the loopless two-point graph. -/
theorem boolean_rectangles (b : Bool) :
    ∃ W : Host Bool, p W = 1 / 2 ∧ (∀ x, deg W x = p W) ∧ Rectangular W ∧
      W.w true b = 1 ∧ W.w true (!b) = 0 ∧ W.w false (!b) = 1 ∧ W.w false b = 0 ∧
      ∀ k x y, path W k x y = 0 ∨ path W k x y = 2 * p W ^ (k + 1) := by
  let σ := fun x : Bool => if x then b else !b
  have hi : Function.Involutive σ := by
    intro x
    cases x <;> cases b <;> rfl
  refine ⟨involutionHost σ hi, ?_, ?_, involution_rectangle σ hi, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [involution_density]
  · intro x
    rw [involution_degree, involution_density]
  · cases b <;> simp [involutionHost, σ]
  · cases b <;> simp [involutionHost, σ]
  · cases b <;> simp [involutionHost, σ]
  · cases b <;> simp [involutionHost, σ]
  · intro k
    simpa only [Fintype.card_bool, Nat.cast_ofNat] using involution_flat σ hi k

end
end Theta
