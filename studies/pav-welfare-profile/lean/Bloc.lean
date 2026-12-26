import Accounting
import Mathlib.Algebra.BigOperators.Fin

/-! Integer voter counts and an explicit family of extremal elections. -/

namespace Approval
open Finset
noncomputable section

variable {C : Type} [DecidableEq C] [Fintype C]

/-- b voters approve the entire bloc B and each candidate outside
B has t private supporters. -/
def bloc (B : Finset C) (b t : ℕ) : Fin b ⊕ (Fin t × ↥(Bᶜ : Finset C)) → Finset C
  | .inl _ => B
  | .inr x => {x.2.val}

theorem bloc_sum (B W : Finset C) (b t : ℕ) (g : ℕ → ℝ)
    (h0 : g 0 = 0) (h1 : g 1 = 1) :
    ∑ v, g (count W (bloc B b t v)) =
      b * g (count W B) + t * (W.card - count W B : ℝ) := by
  have h (x : C) : g (count W {x}) = if x ∈ W then 1 else 0 := by
    by_cases hx : x ∈ W <;> simp [count, hx, h1, h0]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [bloc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, h]
  have e : (Bᶜ : Finset C) ∩ W = W \ B := by ext; simp [and_comm]
  rw [← sum_subtype (Bᶜ : Finset C) (fun _ => Iff.rfl) (fun x => if x ∈ W then (1 : ℝ) else 0),
    sum_ite_mem, e, sum_const, nsmul_eq_mul, mul_one, card_sdiff, inter_comm B W,
    Nat.cast_sub (card_le_card inter_subset_left)]
  rfl

theorem bloc_score {a : ℕ → ℝ} (ha : Regular a) (B W : Finset C) (b t : ℕ) :
    score a (bloc B b t) W =
      b * points a (count W B) + t * (W.card - count W B : ℝ) :=
  bloc_sum _ _ _ _ (points a) (by simp [points]) (by simp [points, ha.1])

theorem bloc_welfare (B W : Finset C) (b t : ℕ) :
    welfare (bloc B b t) W =
      b * (count W B : ℝ) + t * (W.card - count W B : ℝ) :=
  bloc_sum _ _ _ _ (fun x => (x : ℝ)) (by simp) (by simp)

/-- The shared names and the bloc's names within W are nested. -/
theorem committees (r d s : ℕ) (hs : s ≤ d+r) :
    ∃ W U B : Finset (Fin (d+r+d)), Shape W U r d ∧
      count W B = s ∧ count U B = d + min r s ∧ B.card = d + s := by
  obtain ⟨W, _, hw⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (d+r+d))))
    (show d+r ≤ univ.card by simp)
  obtain ⟨E,he,hE⟩ := exists_subset_card_eq (s := W) (show r ≤ W.card by omega)
  have hex : ∃ S ⊆ W, S.card = s ∧ (E ∩ S).card = min r s := by
    rcases le_total r s with h | h
    · obtain ⟨S,h1,h2,h3⟩ := exists_subsuperset_card_eq he (show E.card ≤ s by omega)
        (show s ≤ W.card by omega)
      exact ⟨S,h2,h3,by rw [inter_eq_left.mpr h1, hE, min_eq_left h]⟩
    · obtain ⟨S,h1,h2⟩ := exists_subset_card_eq (s := E) (show s ≤ E.card by omega)
      exact ⟨S,h1.trans he,h2,by rw [inter_eq_right.mpr h1, h2, min_eq_right h]⟩
  obtain ⟨S,hS,hsc,hI⟩ := hex
  let J := univ \ W
  have hj : J.card = d := by simp [J, card_sdiff_of_subset, hw]
  have sep : Disjoint J W := disjoint_sdiff.symm
  have hcut (X : Finset (Fin (d+r+d))) (hx : X ⊆ W) : W ∩ (J ∪ X) = X := by
    rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp sep.symm,
        empty_union, inter_eq_right.mpr hx]
  refine ⟨W, J ∪ E, J ∪ S, ⟨hw, ?_, by rw [hcut _ he, hE]⟩, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint (sep.mono_right he), hj, hE]
  · rw [count, hcut _ hS, hsc]
  · rw [count, union_comm J E, union_comm J S, ← inter_union_distrib_right,
      card_union_of_disjoint ((sep.mono_right (inter_subset_left.trans he)).symm),
      hI, hj, add_comm]
  · rw [card_union_of_disjoint (sep.mono_right hS), hj, hsc]

end
end Approval
