import Complete

/-! Calibration and correction of the physical network parameters. -/

namespace Shunt
open Finset
noncomputable section

variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]

/-- An arbitrary mask design is guaranteed to correct e erasures and f
replacements under every choice of intermediate settings exactly under
this signed coverage condition. -/
theorem universal_correction (S : R → Finset V) {z : R → V → ℝ}
    (hz : ∀ j, Binary (z j)) (e f : ℕ) :
    (∀ G, Meets S z G → Corrects G e f) ↔ Coverage S (e + 2*f + 1) := by
  simp_rw [correction_distance]
  exact universal_distance S hz _

/-- With a common setting within each pair the quantifier over settings
drops out. Different rows can use different common settings. -/
theorem pair_correction (a b : R → V) {p : R → ℝ} (hp : ∀ j, 0 < p j ∧ p j < 1)
    {z : R → V → ℝ} (hz : ∀ j, Binary (z j)) (e f : ℕ) :
    Corrects (fun j => duo (a j) (b j) (p j) (z j)) e f ↔
      Coverage (fun j => {a j,b j}) (e + 2*f + 1) := by
  rw [correction_distance, pair_distance a b hp hz]

omit [Fintype R] [DecidableEq R] in
theorem no_leak (A B : Net V) (ha : ∀ i, A.leak i = 0) (hb : ∀ i, B.leak i = 0)
    (h : SparseMatch A B) : A = B := by
  have he (C : Net V) (hc : ∀ i, C.leak i = 0) : base C = fun _ => 1 := by
    apply nodal_injective C (g := 0) (fun _ => le_rfl)
    rw [base,volt_eq C (g := 0) (fun _ => le_rfl)]
    funext i
    simp [nodal_apply,hc]
  exact recover A B (match_of_sparse A B h) ((he A ha).trans (he B hb).symm)

section
variable {I : Type} [Fintype I] [LinearOrder I]

/-- Complete pair calibration has exact distance n−1 for n at least five. -/
theorem complete_radius (hn : 5 ≤ Fintype.card I) {p : Pairs I → ℝ}
    (hp : ∀ j, 0 < p j ∧ p j < 1) {z : Pairs I → I → ℝ}
    (hz : ∀ j, Binary (z j)) (e f : ℕ) :
    Corrects (fun j : Pairs I => duo j.val.1 j.val.2 (p j) (z j)) e f ↔
      e + 2*f < Fintype.card I - 1 :=
  (pair_correction (fun j : Pairs I => j.val.1) (fun j => j.val.2) hp hz e f).trans
    (all_pairs_coverage hn _)

theorem five_taps :
    Corrects (fun j : Pairs (Fin 5) => duo j.val.1 j.val.2 (1/2) 0) 1 1 ∧
    ¬ Corrects (fun j : Pairs (Fin 5) => duo j.val.1 j.val.2 (1/2) 0) 0 2 := by
  have h := complete_radius (I := Fin 5) (p := fun _ => 1/2) (z := fun _ => 0)
    (by simp) (by intro j; norm_num) (fun _ _ => Or.inl rfl)
  rw [h,h]
  decide

end
end
end Shunt
