import Separation

/-!
# A degree-dependent estimate for the first positive root

A finite deletion induction proves the symmetric local lemma criterion
for the real partition functions. Bernoulli's inequality gives a convenient
elementary constant.
-/

open Finset
open scoped Classical
noncomputable section
namespace Shearer
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p : V → ℝ}
    {S T : Finset V} {d : ℕ} {b r : ℝ}

/-- The deletion estimate telescopes over an arbitrary set of vertices. -/
theorem degree_ratio (hd : ∀ u : V, (univ.filter (fun v => G.Adj u v)).card ≤ d)
    (hr : 0 ≤ r) (hr1 : r < 1) (hp : ∀ i, p i ≤ r * (1-r)^d) (ht : T ⊆ S) :
    (1-r)^(S \ T).card * Z G p T ≤ Z G p S := by
  have ha := sub_pos.mpr hr1
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases eq_or_ssubset_of_subset ht with rfl | hs
    · simp
    obtain ⟨u, hu, hw⟩ := ssubset_iff_exists_subset_erase.mp hs
    let W := S.erase u
    let D := away G W u
    have hdw : D ⊆ W := away_sub G W u
    have hws : W ⊂ S := erase_ssubset hu
    have hn : 0 ≤ Z G p D := by
      have h := ih D (Finset.ssubset_of_subset_of_ssubset hdw hws) (empty_subset D)
      rw [Z_empty, mul_one] at h
      exact le_trans (pow_nonneg ha.le _) h
    have hk : (W \ D).card ≤ d := by
      refine le_trans (card_le_card ?_) (hd u)
      intro v hv
      obtain ⟨hvW, hvD⟩ := mem_sdiff.mp hv
      exact mem_filter.mpr ⟨mem_univ _, by_contra fun h => hvD (mem_filter.mpr ⟨hvW, h⟩)⟩
    have hcost : p u * Z G p D ≤ r * Z G p W := by
      calc
        _ ≤ r * (1-r)^(W \ D).card * Z G p D := by
          refine mul_le_mul_of_nonneg_right ((hp u).trans ?_) hn
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one ha.le (sub_le_self _ hr) hk) hr
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ih W hws hdw) hr
    have hcnt : (S \ T).card = (W \ T).card + 1 := by
      rw [card_sdiff_of_subset ht, card_sdiff_of_subset hw]
      have hW : W.card + 1 = S.card := card_erase_add_one hu
      have hT : T.card ≤ W.card := card_le_card hw
      rw [← hW, Nat.add_comm, Nat.add_sub_assoc hT, Nat.add_comm]
    rw [hcnt, pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih W hws hw) ha.le).trans ?_
    have he := Z_insert G p (notMem_erase u S)
    rw [insert_erase hu] at he
    rw [he]
    change (1-r) * Z G p W ≤ Z G p W - p u * Z G p D
    linarith only [hcost]

theorem degree_criterion (hd : ∀ u : V, (univ.filter (fun v => G.Adj u v)).card ≤ d)
    (hr : 0 ≤ r) (hr1 : r < 1) (hp : ∀ i, p i ≤ r * (1-r)^d) : Interior G p univ := by
  intro S _
  have h := degree_ratio hd hr hr1 hp (empty_subset S)
  rw [Z_empty, mul_one] at h
  exact lt_of_lt_of_le (pow_pos (sub_pos.mpr hr1) _) h

theorem degree_first (hc : G.Connected) (hb : First G b) {d : ℕ}
    (hd : ∀ u : V, (univ.filter (fun v => G.Adj u v)).card ≤ d) :
    1 ≤ (4 * ((d : ℝ) + 1)) * b := by
  let r := 1 / (2 * ((d : ℝ) + 1))
  have hr : 0 < r := by unfold r; positivity
  have he : (2 * ((d : ℝ) + 1)) * r = 1 := by
    unfold r
    exact mul_one_div_cancel (by positivity)
  have hr1 : r < 1 := by linarith [mul_nonneg (Nat.cast_nonneg d) hr.le]
  have hpow : 1/2 ≤ (1-r)^d := by
    rw [sub_eq_add_neg]
    linarith only [one_add_mul_le_pow (show -2 ≤ -r by linarith) d, he, hr]
  by_contra! h
  have hb' : b ≤ r * (1-r)^d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow hr.le)
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 4 * ((d : ℝ) + 1) by positivity)
    linarith only [he, h]
  have hpos := degree_criterion (p := fun _ => b) hd hr.le hr1 (fun _ => hb') univ Subset.rfl
  exact hpos.ne' (first_boundary hc hb).2.1

end Shearer
