import Saturation
import TwoBypass
import Sharp

/-! Exhaustion of the equality cases outside dimension three. -/
namespace Kemeny
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {f g : V → V}

theorem tight_unique (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1)
    (hx0 : 0 < excess P) (ht : Tight P) (hn : Fintype.card V ≠ 3)
    (hf : f ∈ supported P) (hg : g ∈ supported P) : f = g :=
  tour_square_unique (mem_supported.mp hf).1 (mem_supported.mp hg).1 hn
    (fun i => tight_steps hp hd hx hx0 ht hf _ _ (step_pos hp hg i))
    (fun i => tight_steps hp hd hx hx0 ht hg _ _ (step_pos hp hf i))

theorem pairs_pos_two {i k : V} (hik : i ≠ k) (hn : Fintype.card V = 2) (g : V → V) :
    0 < pairs g := by
  have hall : ({i, k} : Finset V) = univ := eq_of_subset_of_card_le
    (subset_univ _) (by simp [hn, hik])
  have hh : Hits g {i, k} := by
    rw [hall]
    intro T ht _
    obtain ⟨r,hr⟩ := ht
    exact ⟨r,hr,mem_univ _⟩
  refine (sum_pos_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => ?_)).mpr
    ⟨i, mem_univ _, (sum_pos_iff_of_nonneg (fun _ _ => ?_)).mpr
      ⟨k, mem_univ _, ?_⟩⟩
  · split <;> simp
  · split <;> simp
  · simp [hik, hh]

/-- A second bypass row would contribute strictly positive uncovered cost.
On two vertices the new map can have no roots, so we use its two-root term. -/
theorem tight_single (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1)
    (ht : Tight P)
    (hn2 : 2 ≤ Fintype.card V) (hf : f ∈ supported P)
    (hUnique : ∀ g ∈ supported P, g = f)
    {i k : V} (hi : 0 < P i (f (f i))) (hk : 0 < P k (f (f k))) : i = k := by
  by_contra hik
  let g := change (change f i (f (f i))) k (f (f k))
  have hft := (mem_supported.mp hf).1
  have hg : g ∉ supported P := by
    intro he
    have h := hUnique _ he
    have : f (f k) = f k := by simpa [g] using congrFun h k
    exact bypass_ne hft k hn2 this
  have hw : 0 < wt P g := by
    apply prod_pos
    intro x _
    by_cases hxk : x = k
    · subst x; simpa [g] using hk
    by_cases hxi : x = i
    · subst x; simpa [g, change_ne hik] using hi
    simpa [g, change_ne hxk, change_ne hxi] using step_pos hp hf x
  have hcost : 0 < wt P g * cost (excess P) g := by
    by_cases hr : (roots g).Nonempty
    · exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hx)
        (mul_pos hw (Nat.cast_pos.mpr (card_pos.mpr hr)))) (outside_bound hp hg _)
    have h2 : Fintype.card V = 2 := by
      by_contra hn'
      exact hr (double_bypass_nonempty hft (by omega) hik)
    apply mul_pos hw
    simpa [cost, not_nonempty_iff_eq_empty.mp hr] using pairs_pos_two hik h2 g
  obtain ⟨u, hu, a, b, he⟩ := tight_coverage hp hd hx ht hg hcost
  rw [hUnique _ hu] at he
  exact double_bypass_not_single hft hn2 hik a b he

omit [DecidableEq V] in
theorem entry_le (hp : Law P) (i j : V) : P i j ≤ 1 :=
  (single_le_sum (f := P i) (fun _ _ => hp.1 i _) (mem_univ j)).trans_eq (hp.2 i)

omit [DecidableEq V] in
theorem unit_row (hp : Law P) {i j : V} (h : P i j = 1) {k : V} (hk : j ≠ k) :
    P i k = 0 := by
  classical
  have s : ∑ l ∈ univ.erase j, P i l = 0 := by rw [sum_erase_eq_sub (mem_univ _), hp.2, h, sub_self]
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => hp.1 i _)).mp s k
    (mem_erase.mpr ⟨Ne.symm hk, mem_univ _⟩)

theorem as_bypass (hp : Law P) (hf : Tour f) (hn : 2 ≤ Fintype.card V) (i : V)
    (hs : ∀ j, 0 < P i j → j = f i ∨ j = f (f i))
    (ho : ∀ k, k ≠ i → P k (f k) = 1) :
    P = bypass f i (1 - P i (f i)) := by
  have hnz (j : V) (h : j ≠ f i) (h' : j ≠ f (f i)) : P i j = 0 :=
    le_antisymm (le_of_not_gt fun hj => h' ((hs j hj).resolve_left h)) (hp.1 _ _)
  have hne := bypass_ne hf i hn
  have he : P i (f (f i)) = 1 - P i (f i) := by
    rw [← hp.2 i, ← sum_erase_eq_sub (f := P i) (mem_univ _)]
    exact (sum_eq_single_of_mem _ (mem_erase.mpr ⟨hne, mem_univ _⟩) fun j hj =>
      hnz j (mem_erase.mp hj).1).symm
  funext k j
  by_cases hk : k = i
  · subst k
    by_cases hj : j = f i
    · subst j; simp [bypass, hne]
    by_cases hj' : j = f (f i)
    · subst j; simp [bypass, he, Ne.symm hne]
    simp [bypass, Ne.symm hj, Ne.symm hj', hnz j hj hj']
  by_cases hj : f k = j
  · subst j; simp [bypass, change_ne hk, ho k hk]
  simp [bypass, change_ne hk, hj, unit_row hp (ho k hk) hj]

theorem tight_form_unique (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1)
    (hx0 : 0 < excess P) (ht : Tight P)
    (hn2 : 2 ≤ Fintype.card V) (hf : f ∈ supported P)
    (hUnique : ∀ g ∈ supported P, g = f) :
    ∃ i, P = bypass f i (1 - P i (f i)) := by
  have hs := tight_steps hp hd hx hx0 ht hf
  have hex : ∃ i, ∀ k, k ≠ i → ¬ 0 < P k (f (f k)) := by
    by_cases h : ∃ i, 0 < P i (f (f i))
    · obtain ⟨i,hi⟩ := h
      exact ⟨i, fun _ hk he => hk (tight_single hp hd hx ht hn2 hf hUnique he hi)⟩
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    exact ⟨i, fun k _ he => h ⟨k, he⟩⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, as_bypass hp (mem_supported.mp hf).1 hn2 i (hs i) ?_⟩
  intro k hk
  rw [← hp.2 k]
  refine (sum_eq_single_of_mem _ (mem_univ _) fun j _ hj => ?_).symm
  refine le_antisymm (le_of_not_gt fun h => hi k hk ?_) (hp.1 k j)
  exact (hs k j h |>.resolve_left hj) ▸ h

end
end Kemeny
