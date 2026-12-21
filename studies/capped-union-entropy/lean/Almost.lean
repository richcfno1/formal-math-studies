import Assembly
import Auxiliary
import Payload

/-! # Entropy arbitrarily close to the support bound below half, from any counterexample -/

namespace Capped
open Finset

variable {I W J : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [Fintype W] [DecidableEq W]
    {A : Finset J → Family I} {B : Finset J → Family W}
    {N M : ℕ}

def spanRows (P : Finset J → Family I) :=
  ((univ : Finset (Finset J)).filter Finset.Nonempty).biUnion P

omit [Fintype I] [DecidableEq J] in
theorem span_single (P : Finset J → Family I) (j : J) : P {j} ⊆ spanRows P :=
  subset_biUnion_of_mem _ (mem_filter.mpr ⟨mem_univ _,singleton_nonempty j⟩)

omit [Fintype I] [DecidableEq J] in
theorem span_upper (P : Finset J → Family I) (b : ℕ)
    (h : ∀ T, 2 ≤ T.card → (P T).card ≤ b)
    (p : Finset I → Prop) [DecidablePred p] :
    ((spanRows P).filter p).card ≤
      (∑ j : J, ((P {j}).filter p).card) + 2^(Fintype.card J)*b := by
  let R := (univ : Finset (Finset J)).filter fun T => 2 ≤ T.card
  have hs : spanRows P ⊆ (univ.biUnion fun j => P {j}) ∪ R.biUnion P := by
    intro x hx
    obtain ⟨T,hT,hx⟩ := mem_biUnion.mp hx
    by_cases h₂ : 2 ≤ T.card
    · exact mem_union_right _ (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,h₂⟩,hx⟩)
    have hp := card_pos.mpr (mem_filter.mp hT).2
    obtain ⟨j,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
    exact mem_union_left _ (mem_biUnion.mpr ⟨j,mem_univ _,hx⟩)
  have hsub := filter_subset_filter p hs
  rw [filter_union,filter_biUnion] at hsub
  refine (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le ((card_filter_le _ _).trans ?_)))
  apply le_trans (card_biUnion_le_card_mul R P b fun T ht => h T (mem_filter.mp ht).2)
  rw [← Fintype.card_finset]
  exact Nat.mul_le_mul_right _ (card_le_univ _)

theorem mix_gap (ha : System A N) (hd : Suppresses B M) (t k : ℕ)
    (T : Finset J) (ht : 2 ≤ T.card) :
    (mix A B t k T).card ≤ N^t * (M-1)^k := by
  rw [mix,tensor_card,power_card,power_card]
  have hh := hd.gap T ht
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (ha.small T ht) _)
    (Nat.pow_le_pow_left (by omega) _)

theorem mix_size (ha : System A N) (hb : System B M) (hd : Suppresses B M)
    (t k : ℕ) (hk : 0 < k) :
    Fintype.card J * (N^t*M^k) ≤ (spanRows (mix A B t k)).card ∧
    (spanRows (mix A B t k)).card ≤ Fintype.card J * (N^t*M^k) +
      2^Fintype.card J * (N^t*(M-1)^k) := by
  constructor
  · have hh : univ.biUnion (fun j => mix A B t k {j}) ⊆ spanRows (mix A B t k) :=
      biUnion_subset.mpr fun j _ => span_single _ j
    have hp : (↑(univ : Finset J) : Set J).PairwiseDisjoint (fun j => mix A B t k {j}) :=
      fun j _ l _ hj => mix_disjoint A hd t k hk j l hj
    simpa only [card_biUnion hp,mix_single ha hb,sum_const,card_univ,smul_eq_mul] using
      card_le_card hh
  · simpa [mix_single ha hb] using span_upper _ _ (mix_gap ha hd t k) (fun _ => True)

omit [Fintype W] in
theorem Suppresses.two (hd : Suppresses B M) (hb : System B M)
    (hr : 3 ≤ Fintype.card J) : 1 < M := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j,l,hne⟩ := exists_pair_ne J
  obtain ⟨x,hx⟩ := card_pos.mp ((hb.single j).symm ▸ hb.pos : 0 < (B {j}).card)
  obtain ⟨y,hy⟩ := card_pos.mp ((hb.single l).symm ▸ hb.pos : 0 < (B {l}).card)
  have h : 0 < (B ({j} ∪ {l})).card := card_pos.mpr ⟨_,hb.closed _ _ _ hx _ hy⟩
  exact lt_of_le_of_lt h (hd.gap _ (by simp [hne]))

theorem produce {v : ℝ} (hr : 3 ≤ Fintype.card J) (hn : 1 < N)
    (ha : System A N) (hp : Preserves A N) (hb : System B M) (hd : Suppresses B M)
    (hv : 0 < v) (hv' : v < 1 - 1 / (Fintype.card J : ℝ)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : Family V),
      1 < F.card ∧ Closed F ∧ (∀ i, 2 * deg F i < F.card) ∧
      v * Real.log F.card < unionEntropy F := by
  obtain ⟨t,k,_,hk,he,hlim⟩ := amplification hr hn (hd.two hb hr) hv hv'
  let P := mix A B t k
  let F := spanRows P
  obtain ⟨hlo,hhi⟩ := mix_size ha hb hd t k hk
  have hm := hb.pos
  have hpos : 0 < N^t * M^k := by positivity
  refine ⟨(Fin t × I) ⊕ (Fin k × W),inferInstance,inferInstance,F,?_,?_,?_,hlim _ _ hlo hhi ?_⟩
  · exact lt_of_lt_of_le (lt_of_lt_of_le (by omega : 1 < Fintype.card J)
      (Nat.le_mul_of_pos_right _ hpos)) hlo
  · intro x hx y hy
    obtain ⟨T,hT,hx⟩ := mem_biUnion.mp hx
    obtain ⟨V,_,hy⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨T ∪ V,mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hT).2.mono subset_union_left⟩,mix_closed ha hb t k T V _ hx _ hy⟩
  · intro i
    exact lt_of_lt_of_le (lt_of_le_of_lt
      (Nat.mul_le_mul_left 2 (span_upper P _ (mix_gap ha hd t k) (fun x => i ∈ x)))
      (mix_low ha hb t k _ he i)) hlo
  · exact entropy_lower F (fun j => P {j}) _ (N^t) hpos (by positivity)
      (span_single P) (mix_single ha hb t k) (mix_disjoint A hd t k hk) (mix_fiber hp hb t k)

end Capped
