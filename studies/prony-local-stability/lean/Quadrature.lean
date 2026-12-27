import MomentDefs
import SpectralPencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Construction of an interior Gaussian rule from strict localizing inequalities.
The Hankel recurrence makes every dual eigenvector a geometric progression.
This forces simple eigenvalues and nonzero quadrature weights. -/

noncomputable section
open Matrix
namespace Prony

variable {n : ℕ} {L U : ℝ} {m : ℕ → ℝ}

def momentMatrix (n : ℕ) (m : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => m (i.val + j.val)

theorem moment_symmetric (n : ℕ) (m : ℕ → ℝ) : (momentMatrix n m).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  rw [star_trivial]
  exact congrArg m (Nat.add_comm j.val i.val)

theorem form_matrix (m : ℕ → ℝ) (v : Fin n → ℝ) :
    form m v = v ⬝ᵥ momentMatrix n m *ᵥ v := by
  simp only [form, dotProduct, Matrix.mulVec, momentMatrix, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem form_lower (L : ℝ) (m : ℕ → ℝ) (v : Fin n → ℝ) :
    form (lower L m) v =
      v ⬝ᵥ momentMatrix n (fun k => m (k + 1)) *ᵥ v - L * (v ⬝ᵥ momentMatrix n m *ᵥ v) := by
  rw [form_matrix]
  change v ⬝ᵥ (momentMatrix n (fun k => m (k + 1)) - L • momentMatrix n m) *ᵥ v = _
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

theorem form_upper (U : ℝ) (m : ℕ → ℝ) (v : Fin n → ℝ) :
    form (upper U m) v =
      U * (v ⬝ᵥ momentMatrix n m *ᵥ v) - v ⬝ᵥ momentMatrix n (fun k => m (k + 1)) *ᵥ v := by
  rw [form_matrix]
  change v ⬝ᵥ (U • momentMatrix n m - momentMatrix n (fun k => m (k + 1))) *ᵥ v = _
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

theorem moment_posDef (hLU : L < U) (hl : PD n (lower L m)) (hu : PD n (upper U m)) :
    (momentMatrix n m).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨moment_symmetric n m, ?_⟩
  intro v hv
  rw [star_trivial]
  have h₁ := hl v hv
  have h₂ := hu v hv
  rw [form_lower] at h₁
  rw [form_upper] at h₂
  apply (mul_pos_iff_of_pos_left (sub_pos.mpr hLU)).mp
  linarith

/-- The first `n-1` rows of the shifted pencil are the last `n-1` rows
of the denominator. This also covers the one-dimensional case. -/
theorem geometric_dual (hn : 0 < n) {v : Fin n → ℝ} {x : ℝ}
    (he : momentMatrix n (fun k => m (k + 1)) *ᵥ v = x • momentMatrix n m *ᵥ v)
    (r : Fin n) :
    (momentMatrix n m *ᵥ v) r = (momentMatrix n m *ᵥ v) ⟨0, hn⟩ * x ^ r.val := by
  obtain ⟨k, hk⟩ := r
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < n := by omega
    have hrow : (momentMatrix n m).row ⟨k+1, hk⟩ =
        (momentMatrix n (fun t => m (t+1))).row ⟨k, hk'⟩ := by
      funext j
      exact congrArg m (show k + 1 + j.val = k + j.val + 1 by omega)
    rw [mulVec_apply, hrow, ← mulVec_apply, he, Pi.smul_apply, smul_eq_mul, ih hk']
    rw [pow_succ]
    ring

/-- Orthogonality prevents vanishing leading coordinates and repeated nodes. -/
theorem geometric_simple {v u : Fin n → Fin n → ℝ} {c x : Fin n → ℝ}
    (hg : ∀ i r, u i r = c i * x i ^ r.val)
    (ho : ∀ i j, v i ⬝ᵥ u j = if i = j then 1 else 0) :
    (∀ i, c i ≠ 0) ∧ Function.Injective x := by
  have hd (i : Fin n) : v i ⬝ᵥ u i = 1 := by simpa using ho i i
  have hc (i : Fin n) : c i ≠ 0 := by
    intro he
    have hz : u i = 0 := by
      funext r
      rw [hg, he, zero_mul, Pi.zero_apply]
    have hi := hd i
    rw [hz, dotProduct_zero] at hi
    exact zero_ne_one hi
  refine ⟨hc, ?_⟩
  intro i j hij
  by_contra hne
  have he : c i • u j = c j • u i := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, hg, hij]
    ring
  have ht := congrArg (fun z => v i ⬝ᵥ z) he
  simp only [dotProduct_smul, smul_eq_mul, ho, ite_eq_right hne, ite_true, mul_zero, mul_one] at ht
  exact hc j ht.symm

/-- The two spectral expansions cover all observed indices, including
the final odd moment. -/
theorem expansion_moments (hn : 0 < n) {u : Fin n → Fin n → ℝ} {c x : Fin n → ℝ}
    (hg : ∀ i r, u i r = c i * x i ^ r.val)
    (h₀ : ∀ r s : Fin n, m (r.val + s.val) = ∑ i, u i r * u i s)
    (h₁ : ∀ r s : Fin n, m (r.val + s.val + 1) = ∑ i, u i r * (x i * u i s))
    (k : ℕ) (hk : k < 2*n) : m k = ∑ i, c i ^ 2 * x i ^ k := by
  cases k with
  | zero =>
    simpa [hg, sq] using h₀ ⟨0, hn⟩ ⟨0, hn⟩
  | succ k =>
    let r : Fin n := ⟨k / 2, by omega⟩
    let s : Fin n := ⟨k - k / 2, by omega⟩
    have hrs : k = r.val + s.val := by dsimp [r, s]; omega
    rw [hrs, h₁]
    apply Finset.sum_congr rfl
    intro i _
    rw [hg, hg, pow_succ, pow_add]
    ring

/-- Strict positivity of both localizing forms gives an exact rule with
`n` distinct interior nodes and strictly positive masses. -/
theorem quadrature (hn : 0 < n) (hLU : L < U)
    (hl : PD n (lower L m)) (hu : PD n (upper U m)) :
    ∃ x a : Fin n → ℝ, Rule L U m x a := by
  let H := momentMatrix n m
  let B := momentMatrix n (fun k => m (k + 1))
  obtain ⟨x, v, hanti, he, ho, h₀, h₁⟩ :=
    pencil_expansion H B (moment_posDef hLU hl hu) (moment_symmetric _ _)
  let u (i : Fin n) := H *ᵥ v i
  let c (i : Fin n) := u i ⟨0, hn⟩
  have hg (i r : Fin n) : u i r = c i * x i ^ r.val := geometric_dual hn (he i) r
  obtain ⟨hc, hxi⟩ := geometric_simple hg ho
  have hb (i : Fin n) : L < x i ∧ x i < U := by
    have hd : v i ⬝ᵥ H *ᵥ v i = 1 := by simpa using ho i i
    have hv : v i ≠ 0 := by
      intro hz
      rw [hz, zero_dotProduct] at hd
      exact zero_ne_one hd
    have hl' := hl (v i) hv
    have hu' := hu (v i) hv
    rw [form_lower, he, dotProduct_smul, smul_eq_mul, hd, mul_one, mul_one] at hl'
    rw [form_upper, he, dotProduct_smul, smul_eq_mul, hd, mul_one, mul_one] at hu'
    exact ⟨sub_pos.mp hl', sub_pos.mp hu'⟩
  refine ⟨fun i => x i.rev, fun i => c i.rev ^ 2, ?_, fun i => (hb i.rev).1,
    fun i => (hb i.rev).2, fun i => sq_pos_of_ne_zero (hc i.rev), ?_⟩
  · intro i j hij
    have h := Fin.rev_lt_rev.mpr hij
    exact lt_of_le_of_ne (hanti h.le) (fun e => h.ne' (hxi e))
  · intro k hk
    exact (expansion_moments (m := m) hn hg h₀ h₁ k hk).trans
      (Equiv.sum_comp (Fin.revPerm (n := n)) (fun i => c i ^ 2 * x i ^ k)).symm

end Prony
