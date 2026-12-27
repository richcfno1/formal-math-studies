import Frontier

/-! Arbitrary numbers of queues under within-row reflection symmetry.
Job indices label queue positions. An order gives the forward position of each job. -/
noncomputable section
open Finset
namespace Queue

variable {I : Type} [LinearOrder I] [Fintype I] {g : I → ℕ} {b μ : I → ℝ}

/-- Rows are sorted by mean and position ties within a row use the index order. -/
def orderMC (g : I → ℕ) (i j : I) := g i < g j ∨ (g i = g j ∧ i ≤ j)

def permutationOrder (rank : I → ℕ) (i j : I) := rank i ≤ rank j

/-- A probability for each ordered pair, including diagonal probabilities one.
Every distribution over total orders satisfies these marginal constraints. -/
def Margins (w : I → I → ℝ) :=
  (∀ i j, 0 ≤ w i j) ∧ (∀ i, w i i = 1) ∧ ∀ i j, i ≠ j → w i j + w j i = 1

def finish (w : I → I → ℝ) (t : I → ℝ) := ∑ i, ∑ j, w i j * t i

open scoped Classical

def blockOrder (g : I → ℕ) (i j : I) : ℝ := if orderMC g i j then 1 else 0

def Arrangement (g : I → ℕ) (b t : I → ℝ) :=
  ∃ e : Equiv.Perm I, (∀ i, g (e i) = g i) ∧ ∀ i, t i = b (e i)

def Mirrored (g : I → ℕ) (b μ : I → ℝ) :=
  (∀ i j, g i ≤ g j → μ i ≤ μ j) ∧
  ∃ e : Equiv.Perm I, (∀ i, g (e i) = g i) ∧ ∀ i, b (e i) + b i = 2*μ i

omit [Fintype I] [LinearOrder I] in
theorem deterministic_margins (rank : I → ℕ) (hr : Function.Injective rank) :
    Margins (fun i j => if permutationOrder rank i j then 1 else 0) := by
  refine ⟨fun _ _ => by dsimp only; split <;> norm_num,fun i => by simp [permutationOrder],?_⟩
  intro i j h
  rcases lt_or_gt_of_ne (hr.ne h) with h|h
  · simp [permutationOrder,h.le,h.not_ge]
  · simp [permutationOrder,h.le,h.not_ge]

omit [Fintype I] [LinearOrder I] in
theorem mixed_margins {v w : I → I → ℝ} (hv : Margins v) (hw : Margins w)
    {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    Margins (fun i j => p*v i j+(1-p)*w i j) := by
  refine ⟨fun i j => add_nonneg (mul_nonneg hp (hv.1 i j))
    (mul_nonneg (sub_nonneg.mpr hu) (hw.1 i j)),fun i => ?_,fun i j h => ?_⟩
  · dsimp only
    rw [hv.2.1,hw.2.1]
    ring
  linear_combination p * hv.2.2 i j h + (1-p)*hw.2.2 i j h

omit [Fintype I] in
theorem mc_margins (g : I → ℕ) : Margins (blockOrder g) := by
  refine ⟨fun _ _ => by unfold blockOrder; split <;> norm_num,fun i => by simp [blockOrder,orderMC],?_⟩
  intro i j h
  rcases lt_trichotomy (g i) (g j) with he | he | he
  · simp [blockOrder,orderMC,he,he.not_gt,he.ne,he.ne']
  · rcases lt_or_gt_of_ne h with h|h <;> simp [blockOrder,orderMC,he,h.le,h.not_ge]
  simp [blockOrder,orderMC,he,he.not_gt,he.ne,he.ne']

theorem central_best {w : I → I → ℝ} (hw : Margins w) (hm : Mirrored g b μ) :
    finish (blockOrder g) μ ≤ finish w μ := by
  have pairbound (i j : I) (he : orderMC g i j) :
      blockOrder g i j * μ i + blockOrder g j i * μ j ≤ w i j * μ i + w j i * μ j := by
    by_cases hi : i = j
    · subst j
      rw [hw.2.1,(mc_margins g).2.1]
    have hv : blockOrder g i j = 1 := by simp [blockOrder,he]
    have hm' := hm.1 i j (he.elim le_of_lt (fun h => h.1.le))
    have hv' : blockOrder g j i = 0 := by linarith [(mc_margins g).2.2 i j hi]
    rw [hv,hv']
    linarith [mul_nonneg (hw.1 j i) (sub_nonneg.mpr hm'),
      congrArg (fun t => t * μ i) (hw.2.2 i j hi)]
  have h₀ : (∑ i, ∑ j, (blockOrder g i j * μ i + blockOrder g j i * μ j)) ≤
      ∑ i, ∑ j, (w i j * μ i + w j i * μ j) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases h : orderMC g i j
    · exact pairbound i j h
    have h' : orderMC g j i := by
      unfold orderMC at *
      rcases lt_trichotomy (g i) (g j) with h₁|h₁|h₁
      · exact (h (.inl h₁)).elim
      · exact .inr ⟨h₁.symm,le_of_not_ge fun h₂ => h (.inr ⟨h₁,h₂⟩)⟩
      exact .inl h₁
    simpa only [add_comm] using pairbound j i h'
  simp only [sum_add_distrib] at h₀
  rw [sum_comm (f:=fun i j => blockOrder g j i * μ j),
    sum_comm (f:=fun i j => w j i * μ j)] at h₀
  unfold finish
  linarith

omit [LinearOrder I] [Fintype I] in
theorem reflected (hm : Mirrored g b μ) {t : I → ℝ} (ht : Arrangement g b t) :
    Arrangement g b (fun i => 2*μ i - t i) := by
  obtain ⟨e,he,he'⟩ := ht
  obtain ⟨ha,f,hf,hf'⟩ := hm
  refine ⟨e.trans f,fun i => (hf (e i)).trans (he i),fun i => ?_⟩
  have hv := le_antisymm (ha _ _ (he i).le) (ha _ _ (he i).ge)
  dsimp only
  rw [Equiv.trans_apply,he',← hv]
  linarith [hf' (e i)]

omit [LinearOrder I] in
theorem two_costs (μ t : I → ℝ) (w : I → I → ℝ) :
    finish w (fun i => 2*μ i - t i) = 2*finish w μ - finish w t := by
  unfold finish
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Comparator u may be any legal order in the original scenario.
In the reflected scenario it suffices to compare against Min-Cost. -/
theorem reflected_two (hm : Mirrored g b μ) {t : I → ℝ} (ht : Arrangement g b t)
    {w : I → I → ℝ} (hw : Margins w) (u : I → I → ℝ) {R : ℝ}
    (h₁ : finish w t - finish u t ≤ R)
    (h₂ : ∀ s, Arrangement g b s → finish w s - finish (blockOrder g) s ≤ R) :
    finish (blockOrder g) t - finish u t + 2*(finish w μ - finish (blockOrder g) μ) ≤ 2*R ∧
      finish (blockOrder g) t - finish u t ≤ 2*R := by
  have h := h₂ _ (reflected hm ht)
  rw [two_costs,two_costs] at h
  have hc := central_best hw hm
  constructor <;> linarith

end Queue
