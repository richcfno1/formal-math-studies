import Symmetric
import Almost

/-!
# A high-entropy test for Frankl's conjecture

If there is any counterexample, then there are counterexamples whose
unions of two independent uniform members have entropy arbitrarily
close to the logarithm of the number of members, in relative terms.
-/

namespace Capped
open Finset

def Frankl : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (F : Family I),
    1 < F.card → Closed F → ∃ i, F.card ≤ 2 * deg F i

def HighEntropyTest (v : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (F : Family I),
    1 < F.card → Closed F → v * Real.log F.card < unionEntropy F →
      ∃ i, F.card ≤ 2 * deg F i

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem used (F : Family I) (hm : 1 < F.card) : ∃ i, 0 < deg F i := by
  by_contra! h
  have hs : F ⊆ {∅} := by
    intro x hx
    rw [mem_singleton]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (not_lt.mpr (h i)) (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hi⟩⟩)
  have hu := card_le_card hs
  rw [card_singleton] at hu
  omega

theorem amplify_counterexample (F : Family I) (hm : 1 < F.card) (hc : Closed F)
    (hl : ∀ i, 2 * deg F i < F.card) {v : ℝ} (hv : v < 1) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Family V),
      1 < G.card ∧ Closed G ∧ (∀ i, 2 * deg G i < G.card) ∧
      v * Real.log G.card < unionEntropy G := by
  obtain ⟨i,hi⟩ := used F hm
  obtain ⟨s,w,hs,hw,he,hv'⟩ := choose_odd hv F.card hm
  let J := Fin (2*s+1)
  have hr : Fintype.card J = 2*s+1 := Fintype.card_fin _
  obtain ⟨U,fU,dU,A,N,hn,ha,hp⟩ := payload F hc hl hm s hs hr
  obtain ⟨W,fW,dW,B,M,hb,hd⟩ := auxiliary F hc hl i hi w hw (hr.trans he)
  rw [← hr] at hv'
  have hv₀ : 0 < max v (1/2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨V,fV,dV,G,hG,hc',hl',he'⟩ := produce (by omega) hn ha hp hb hd hv₀ hv'
  exact ⟨V,fV,dV,G,hG,hc',hl',
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.log_nonneg (by exact_mod_cast hG.le))) he'⟩

theorem frankl_iff_high {v : ℝ} (hv : v < 1) : Frankl ↔ HighEntropyTest v := by
  refine ⟨fun h I _ _ F hm hc _ => h I F hm hc, ?_⟩
  intro h I _ _ F hm hc
  by_contra! hl
  obtain ⟨V,fV,dV,G,hG,hc',hl',he⟩ := amplify_counterexample F hm hc hl hv
  obtain ⟨i,hi⟩ := h V G hG hc' he
  exact (hl' i).not_ge hi

theorem UniformLoss.frankl {u : ℝ} (h : UniformLoss u) (hu : 1/2 ≤ u) : Frankl := by
  obtain ⟨v,hv,h⟩ := h
  apply (frankl_iff_high hv).mpr
  intro I _ _ F hm hc he
  by_contra! hl
  apply he.not_ge
  apply h I F hm hc
  intro i
  have hp : (0 : ℝ) < F.card := Nat.cast_pos.mpr (by omega)
  apply le_trans _ hu
  rw [frequency,div_le_div_iff₀ hp (by norm_num),one_mul,mul_comm]
  exact_mod_cast (hl i).le

theorem unionEntropy_le (F : Family I) (hm : 1 < F.card) (hc : Closed F) :
    unionEntropy F ≤ Real.log F.card := by
  have hp : (0 : ℝ) < F.card := Nat.cast_pos.mpr (by omega)
  have hz (z : Finset I) (h : z ∉ F) : unionMass F z = 0 := by
    have he : ((F ×ˢ F).filter fun p => p.1 ∪ p.2 = z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hu
      obtain ⟨hum,rfl⟩ := mem_filter.mp hu
      obtain ⟨hx,hy⟩ := mem_product.mp hum
      exact h (hc _ hx _ hy)
    simp [unionMass,unionCount,he]
  have hsum : ∑ z ∈ F, unionMass F z = 1 := by
    rw [← sum_mass F (by omega)]
    exact sum_subset (subset_univ _) fun z _ h => hz z h
  have bound (z : Finset I) :
      unionMass F z * (-Real.log (unionMass F z)) + unionMass F z ≤
      unionMass F z * Real.log F.card + 1 / F.card := by
    have hn : 0 ≤ unionMass F z := by unfold unionMass; positivity
    rcases hn.eq_or_lt with he | he
    · rw [← he,zero_mul,zero_add,zero_mul,zero_add]
      positivity
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 / ((F.card : ℝ) * unionMass F z)
      by positivity)
    rw [Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_mul hp.ne' he.ne'] at hlog
    have hh := mul_le_mul_of_nonneg_left hlog he.le
    rw [mul_sub,mul_sub,show unionMass F z * (1 / ((F.card : ℝ)*unionMass F z)) = 1/F.card by
      field_simp] at hh
    linarith only [hh]
  have h := sum_le_sum (s := F) fun z _ => bound z
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,hsum,one_mul,sum_const,nsmul_eq_mul,
    mul_one_div_cancel hp.ne'] at h
  unfold unionEntropy
  rw [← sum_subset (subset_univ F) (f := fun z => unionMass F z * (-Real.log (unionMass F z)))
    (fun z _ hn => by simp [hz z hn])]
  exact le_of_add_le_add_right h

end Capped
