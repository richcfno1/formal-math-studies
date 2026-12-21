import Transport
import Fibre
import Reindex
import Bound
import Stable

/-! # Single-root tests for a fixed weight vector -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α] [Fintype α] {C : Finset α → Finset α}

theorem edge_estimate (h : ClosedMap C) {a : Finset α → ℝ} (ha : Decr a) (i : α) :
    2 * (∑ s ∈ (univ.erase i).powerset,
      density C a (insert i s) * (gain C s i).card) ≤
      ∑ s ∈ (univ.erase i).powerset, (density C a s - density C a (insert i s)) := by
  have he := sum_le_sum (s := (univ.erase i).powerset) fun s _ => local_density h ha s i
  simp only [sum_add_distrib, ← mul_sum] at he
  rw [sum_sub_distrib]
  linarith only [he,reserve_le h ha i]

theorem weighted_rows (h : ClosedMap C) {l : α → ℝ} (hl : ∀ i, 0 ≤ l i) (ht : Tests C l)
    {a : Finset α → ℝ} (ha : Decr a) :
    (∑ x ∈ rows C, a x * score l x) ≤ 0 := by
  rw [← density_sum h a (score l), expand_score h]
  simp only [mul_sub]
  rw [sum_sub_distrib, sub_nonpos]
  have hb := sum_le_sum (s := univ) (fun j _ =>
    root_boundary h hl ht j (density C a) (density_decr h ha))
  rw [pivot_swap h] at hb
  have he := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (edge_estimate h ha i) (hl i))
  simp only [mul_left_comm (l _) (2 : ℝ), ← mul_sum] at he ⊢
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans he

/-- A fixed nonnegative weight vector passes the stable-family test
if and only if it passes all upper subfamilies for each missing point. -/
theorem single_root_iff (h : ClosedMap C) {l : α → ℝ} (hl : ∀ i, 0 ≤ l i) :
    StableCheck C l ↔ Tests C l := by
  exact ⟨necessary h, fun ht => sufficient_from_decr h ht
    fun _ hd hd' _ ha => weighted_rows hd hl hd' ha⟩

/-- The test using all subfamilies of an event, with no monotonicity constraint. -/
def Cuts (C : Finset α → Finset α) (l : α → ℝ) : Prop :=
  ∀ j : α, ∀ A ⊆ event C j, l j * (A.card : ℝ) ≤
    ∑ s ∈ A, ∑ i ∈ pv A s, l i

theorem event_upper (h : ClosedMap C) (j : α) : upperOn (univ.erase j) (event C j) :=
  fun _ hs _ ht hst => mem_filter.mpr ⟨ht, h.2.1 _ _ hst (mem_filter.mp hs).2⟩

theorem positive_diff (h : ClosedMap C) {l : α → ℝ} (hl : ∀ i, 0 ≤ l i) (ht : Tests C l)
    (j : α) (f : Finset α → ℝ)
    (hn : ∀ s ∈ (univ.erase j).powerset, 0 ≤ f s)
    (hs : ∀ s ∈ (univ.erase j).powerset, s ∉ event C j → f s = 0) :
    l j * (∑ s ∈ (univ.erase j).powerset, f s) ≤ ∑ i ∈ univ.erase j, l i * jump (univ.erase j) f i := by
  obtain ⟨g,gn,gs,hg,gm,gj⟩ := smooth _ _ f (event_upper h j) hn hs
  rw [← gm]
  refine le_trans ?_ (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (gj i hi) (hl i))
  rw [jump_score l j g hg]
  exact le_add_of_nonneg_left (layer_bound _ _ _ _ gn gs hg (ht j))

theorem tests_iff_cuts (h : ClosedMap C) {l : α → ℝ} (hl : ∀ i, 0 ≤ l i) :
    Tests C l ↔ Cuts C l := by
  have ha : Decr (fun _ : Finset α => (1 : ℝ)) :=
    ⟨fun _ => zero_le_one, fun _ _ _ => le_rfl⟩
  constructor
  · intro ht j A he
    have hv : A ⊆ (univ.erase j).powerset := he.trans (filter_subset _ _)
    have hp := positive_diff h hl ht j (onEvent A (fun _ => 1))
      (fun s _ => by unfold onEvent; split <;> norm_num)
      (fun s _ hn => ite_eq_right (fun hmem => hn (he hmem)))
    rw [event_sum hv, jump_pivots hv _ _ ha] at hp
    simpa using hp
  · intro ht j A he hu
    have hv : A ⊆ (univ.erase j).powerset := he.trans (filter_subset _ _)
    let f := onEvent A (fun _ => 1)
    have hm : ∀ s ∈ (univ.erase j).powerset, ∀ t ∈ (univ.erase j).powerset,
        s ⊆ t → f s ≤ f t := by
      intro s _ t hts hst
      by_cases hs : s ∈ A
      · simp [f,onEvent,hs,hu _ hs _ hts hst]
      · simp only [f,onEvent,ite_eq_right hs]
        split <;> norm_num
    have eq := jump_score l j f hm
    have rid : (∑ s ∈ (univ.erase j).powerset, f s * score l s) = ∑ s ∈ A, score l s := by
      have heq : (univ.erase j).powerset.filter (fun s => s ∈ A) = A :=
        filter_mem_eq_inter.trans (inter_eq_right.mpr hv)
      simp only [f,onEvent,ite_mul,one_mul,zero_mul,← sum_filter,heq]
    rw [rid] at eq
    unfold f at eq
    rw [event_sum hv, jump_pivots hv _ _ ha] at eq
    simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at eq
    linarith only [eq,ht j A he]

theorem stable_iff_cuts (h : ClosedMap C) {l : α → ℝ} (hl : ∀ i, 0 ≤ l i) :
    StableCheck C l ↔ Cuts C l :=
  (single_root_iff h hl).trans (tests_iff_cuts h hl)

end
end Trigger
