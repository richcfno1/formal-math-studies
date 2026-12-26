import Minimax

noncomputable section
namespace Preview
namespace Net

variable {V E : Type*} [DecidableEq V] (H : E → Finset V)

/-- Rows are recipients. Only a collector can receive input, and only from sources. -/
def incidence : V ⊕ E → V ⊕ E → ℝ
  | .inr e, .inl v => if v ∈ H e then 1 else 0
  | _, _ => 0

variable [Fintype V] [Fintype E]

def coverageNet : Net (V ⊕ E) where
  K := incidence H
  w := Sum.elim (fun _ => 1) (fun e => (H e).card + (1 : ℝ))
  pos := by
    rintro (v | e)
    · exact zero_lt_one
    · exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  nonneg := by
    rintro (v | e) (u | d) <;> simp [incidence]
    split <;> simp
  strict := by
    rintro (v | e)
    · simp [incidence]
    · simp [Fintype.sum_sum_type,incidence]

theorem source_mix (x : V ⊕ E → ℝ) (v : V) :
    (coverageNet H).mix x (.inl v) = 0 := by
  simp [mix,coverageNet,incidence]

theorem edge_mix (x : V ⊕ E → ℝ) (e : E) :
    (coverageNet H).mix x (.inr e) = ∑ v ∈ H e, x (.inl v) := by
  simp [mix,Fintype.sum_sum_type,coverageNet,incidence,ite_mul,Finset.sum_ite_mem]

theorem coverage_square_zero (x : V ⊕ E → ℝ) :
    (coverageNet H).mix ((coverageNet H).mix x) = 0 := by
  ext i
  cases i <;> simp [edge_mix,source_mix]

variable [DecidableEq E]

def coverageData (V E : Type*) [DecidableEq V] [DecidableEq E] : Data (V ⊕ E) where
  a := Sum.elim (fun _ => 1) (fun _ => 0)
  d := 0
  W := fun _ => 1
  base := by rintro (v | e) <;> simp
  noise := le_rfl
  half := fun _ => zero_le_one

def observed (S : Finset (V ⊕ E)) : Finset V :=
  Finset.univ.filter fun v => Sum.inl v ∈ S

omit [Fintype E] in
theorem observed_card (S : Finset (V ⊕ E)) : (observed S).card ≤ S.card := by
  refine Finset.card_le_card_of_injOn Sum.inl ?_ Sum.inl_injective.injOn
  intro v hv
  exact (Finset.mem_filter.mp hv).2

omit [Fintype E] in
theorem observed_image (T : Finset V) :
    observed (T.image (Sum.inl : V → V ⊕ E)) = T := by
  ext v
  simp [observed]

theorem source_value (S : Finset (V ⊕ E)) (v : V) :
    (coverageNet H).val (coverageData V E) S (.inl v) = if v ∈ observed S then 0 else 1 := by
  rw [val,eqn,source_mix]
  by_cases h : Sum.inl v ∈ S <;> simp [Data.rad,coverageData,observed,h]

theorem collector_value (S : Finset (V ⊕ E)) (e : E) :
    (coverageNet H).val (coverageData V E) S (.inr e) =
      if H e ⊆ observed S then 0 else 1 := by
  have hr : (coverageData V E).rad S (.inr e) = 0 := by simp [Data.rad,coverageData]
  rw [val,eqn,edge_mix,hr,zero_add]
  change min 1 (max 0 (∑ v ∈ H e, (coverageNet H).val (coverageData V E) S (.inl v))) = _
  simp only [source_value]
  split
  next he =>
    rw [Finset.sum_ite_of_true (fun v hv => he hv)]
    simp
  next he =>
    obtain ⟨v, hv, hn⟩ := Finset.not_subset.mp he
    have h : (1 : ℝ) ≤ ∑ u ∈ H e, if u ∈ observed S then (0 : ℝ) else 1 := by
      have h₀ : ∀ u ∈ H e, (0 : ℝ) ≤ if u ∈ observed S then (0 : ℝ) else 1 := by
        intro u _
        split <;> simp
      simpa [hn] using Finset.single_le_sum h₀ hv
    exact min_eq_left (h.trans (le_max_right ..))

/-- We charge only errors at collectors. -/
def edgeWeights (V : Type*) (w : E → ℝ) : V ⊕ E → ℝ :=
  Sum.elim (fun _ => 0) w

omit [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype V] in
theorem edgeWeights_nonneg {w : E → ℝ} (hw : 0 ≤ w) : 0 ≤ edgeWeights V w := by
  rintro (v | e)
  · exact le_rfl
  · exact hw e

theorem coverage_total (w : E → ℝ) (S : Finset (V ⊕ E)) :
    (∑ i, edgeWeights V w i * (coverageNet H).val (coverageData V E) S i) =
      ∑ e with ¬ H e ⊆ observed S, w e := by
  rw [Fintype.sum_sum_type,Finset.sum_filter]
  simp only [edgeWeights,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,
    zero_add,collector_value]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : H e ⊆ observed S <;> simp [h]

/-- Arbitrary adaptive observations, including queries of collectors, are
equivalent to selecting at most k source vertices. -/
theorem coverage_reduction (w : E → ℝ) (hw : 0 ≤ w) (k : ℕ) (z : ℝ) :
    (coverageNet H).possible (coverageData V E) k
      (total (edgeWeights V w) (edgeWeights_nonneg hw) z) ↔
    ∃ T : Finset V, T.card ≤ k ∧ (∑ e with ¬ H e ⊆ T, w e) ≤ z := by
  rw [minimax]
  simp only [total,coverage_total]
  constructor
  · rintro ⟨S,hS,he⟩
    exact ⟨observed S,(observed_card S).trans hS,he⟩
  · rintro ⟨T,hT,he⟩
    exact ⟨T.image Sum.inl,Finset.card_image_le.trans hT,by rw [observed_image]; exact he⟩

theorem induced_weight (w : E → ℝ) (hw : 0 ≤ w) (k : ℕ) (r : ℝ) :
    (coverageNet H).possible (coverageData V E) k
      (total (edgeWeights V w) (edgeWeights_nonneg hw) ((∑ e, w e) - r)) ↔
    ∃ T : Finset V, T.card ≤ k ∧ r ≤ ∑ e with H e ⊆ T, w e := by
  rw [coverage_reduction H w hw]
  apply exists_congr
  intro T
  apply and_congr_right
  intro _
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => H e ⊆ T) w
  constructor <;> intro ha <;> linarith only [h,ha]

/-- Edge labels may repeat. Choosing two distinct endpoints per label and
no repeated unordered pairs specializes this to a simple graph. -/
theorem induced_edges (a b : E → V) (k m : ℕ) :
    (coverageNet (fun e => {a e, b e})).possible (coverageData V E) k
      (total (edgeWeights V (fun _ => (1 : ℝ))) (edgeWeights_nonneg (fun _ => zero_le_one))
        ((Fintype.card E : ℝ) - m)) ↔
    ∃ T : Finset V, T.card ≤ k ∧ m ≤ (Finset.univ.filter (fun e => a e ∈ T ∧ b e ∈ T)).card := by
  have hs (T : Finset V) (e : E) : ({a e,b e} : Finset V) ⊆ T ↔ a e ∈ T ∧ b e ∈ T := by
    rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  simpa [hs] using induced_weight (fun e => {a e,b e}) (fun _ => (1 : ℝ))
    (fun _ => zero_le_one) k (m : ℝ)

end Net
end Preview
