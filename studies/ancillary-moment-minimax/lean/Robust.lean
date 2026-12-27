import Ambiguity

/-! An exact minimax extension theorem under arbitrary signed barycentric constraints. -/

noncomputable section
namespace Ancillary

variable {I J : Type} [Fintype I] [Fintype J]

def Controls (N : I → ℕ) (M : J → ℕ) (p : I → ℝ) (A : J → I → ℝ)
    (d : I → ℕ → ℝ) (e : J → ℕ → ℝ) (R : ℝ) : Prop :=
  ∀ x, -1 ≤ x → x ≤ 1 → ∀ u, Law p A u →
    pay p A u (fun i => risk (N i) (d i) x) (fun j => risk (M j) (e j) x) ≤ R

def Achieves (N : I → ℕ) (M : J → ℕ) (p : I → ℝ) (A : J → I → ℝ) (R : ℝ) : Prop :=
  ∃ d e, Controls N M p A d e R

variable {N : I → ℕ} {M : J → ℕ} {p : I → ℝ} {A : J → I → ℝ}
  {d : I → ℕ → ℝ} {e : J → ℕ → ℝ} {a R L : ℝ}

theorem lower_rigidity (hp : ∀ i, 0 < p i) (ha : 0 < a) (b : Balance N p a R)
    (h : Controls N M p A d e L) :
    R ≤ L ∧ (R = L → ∀ i j, j ≤ N i → d i j = shrink (N i) a j) := by
  apply anchor_comparison hp ha b
  intro x l r
  have u := h x l r 0 (zero_law hp A)
  rw [pay_zero] at u
  exact u

theorem value_lower (hp : ∀ i, 0 < p i) (ha : 0 < a) (b : Balance N p a R)
    (h : Achieves N M p A L) : R ≤ L := by
  obtain ⟨_,_,t⟩ := h
  exact (lower_rigidity hp ha b t).1

def P (N : I → ℕ) (A : J → I → ℝ) (a : ℝ) (j : J) : ℝ :=
  mix (A j) (fun i => centre (N i) a)

def Q (N : I → ℕ) (A : J → I → ℝ) (a : ℝ) (j : J) : ℝ :=
  mix (A j) (fun i => edge (N i) a)

theorem controls_iff (hp : ∀ i, 0 < p i) (ha : 0 < a) (b : Balance N p a R) :
    Controls N M p A d e R ↔
      (∀ i k, k ≤ N i → d i k = shrink (N i) a k) ∧
      ∀ j, Below (M j) (e j) (P N A a j) (Q N A a j) := by
  have aux (r : ∀ i k, k ≤ N i → d i k = shrink (N i) a k) (x : ℝ) :
      (∀ u, Law p A u →
        pay p A u (fun i => risk (N i) (d i) x) (fun j => risk (M j) (e j) x) ≤ R) ↔
      ∀ j, risk (M j) (e j) x ≤ cap (P N A a j) (Q N A a j) x := by
    have s (i : I) : risk (N i) (d i) x = cap (centre (N i) a) (edge (N i) a) x :=
      (risk_congr x (r i)).trans (shrink_risk _ ha _)
    have v : mix p (fun i => risk (N i) (d i) x) = R := by
      simp only [s]
      rw [mix_cap,b.1,b.2,cap]
      ring
    rw [← v,budget_iff hp]
    simp only [s,mix_cap,P,Q]
  constructor
  · intro h
    have w := (lower_rigidity hp ha b h).2 rfl
    exact ⟨w,fun j x l r => (aux w x).mp (h x l r) j⟩
  · rintro ⟨w,z⟩ x l r
    exact (aux w x).mpr fun j => z j x l r

theorem extension_iff (hp : ∀ i, 0 < p i) (ha : 0 < a) (b : Balance N p a R)
    (hm : ∀ j, 0 < M j) :
    Achieves N M p A R ↔ ∀ j, Feasible (M j) (P N A a j) (Q N A a j) := by
  constructor
  · rintro ⟨d,e,h⟩ j
    exact below_feasible (((controls_iff hp ha b).mp h).2 j)
  · intro h
    choose u hu hv using fun j => line_exists (hm j) (h j)
    exact ⟨fun i => shrink (N i) a,fun j => line (M j) (u j),
      (controls_iff hp ha b).mpr ⟨fun _ _ _ => rfl,fun j => below_line (hu j) (hv j)⟩⟩

theorem finite_test (hp : ∀ i, 0 < p i) (ha : 0 < a) (b : Balance N p a R)
    (hm : ∀ j, 0 < M j) :
    Achieves N M p A R ↔ ∀ j,
      0 ≤ P N A a j ∧ 0 ≤ Q N A a j ∧
      1 ≤ Real.sqrt (M j * P N A a j) + Real.sqrt (Q N A a j) := by
  rw [extension_iff hp ha b hm]
  exact forall_congr' fun j => sqrt_iff (hm j) _ _

end Ancillary
