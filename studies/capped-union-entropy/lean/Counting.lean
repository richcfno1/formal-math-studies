import Layers
import PairCount
import Entropy

/-! # Counting the retained bits and the cost of closing the family -/

namespace Capped
open Finset

def reps (s : ℕ) := (2*s)^2
def width (s : ℕ) := (2*s-1).choose (s-1) * reps s
def retained (s : ℕ) := (2 * (2*s-2).choose (s-2)) * reps s

theorem width_lower (s : ℕ) : (2*s)^2 ≤ width s := by
  have h : 0 < (2*s-1).choose (s-1) := Nat.choose_pos (by omega)
  exact Nat.le_mul_of_pos_left _ h

theorem retained_ratio (s : ℕ) (hs : 2 ≤ s) :
    (2*s-1)*retained s = (2*s-2)*width s := by
  rw [retained, width, ← mul_assoc, pair_ratio s hs, mul_assoc]

variable {J : Type} [Fintype J] [DecidableEq J] (s : ℕ)

def primary (j : J) := layer s (reps s) {j}

def extra (J : Type) [Fintype J] [DecidableEq J] (s : ℕ) : Rows J (reps s) :=
  ((univ : Finset (Finset J)).filter fun T => 2 ≤ T.card).biUnion (layer s (reps s))

theorem primary_sub (j : J) : primary s j ⊆ layers J s (reps s) :=
  layer_sub _ _ (singleton_nonempty j)

theorem primary_card (h : Fintype.card J = 2*s) (j : J) :
    (primary s j).card = 2^width s := by
  rw [primary,layer_card,free_single s h,width]

theorem primary_disjoint (j l : J) (hne : j ≠ l) :
    Disjoint (primary s j) (primary s l) :=
  layer_disjoint _ _ (by simpa using hne)

theorem distinct_bits (j l : J) (hne : j ≠ l) :
    Disjoint (bits s (reps s) {j}) (bits s (reps s) {l}) := by
  rw [disjoint_left]
  rintro (i | ⟨⟨i,U⟩,r⟩)
  · simp
  · simp only [data_bits,mem_singleton]
    rintro ⟨rfl,_⟩ ⟨he,_⟩
    exact hne he

theorem retained_bits (j l : J) :
    bits s (reps s) {j,l} ⊆ bits s (reps s) {j} ∪ bits s (reps s) {l} := by
  rintro (i | ⟨⟨i,U⟩,r⟩)
  · simp
  · simp only [data_bits,mem_union,mem_insert,mem_singleton,insert_subset_iff,
      singleton_subset_iff]
    tauto

theorem union_fibers (h : Fintype.card J = 2*s) (hs : 2 ≤ s) (j l : J)
    (hne : j ≠ l) (z : Finset (Ground J (reps s))) :
    (((primary s j ×ˢ primary s l).filter fun p => p.1 ∪ p.2 = z).card *
      2^retained s) ≤ 2^width s * 2^width s := by
  have hh := pair_count (primary s j) (primary s l) (forced s (reps s) {j})
    (forced s (reps s) {l}) _ _ _
    (fun _ hx => (mem_layer _ _).mp hx) (fun _ hy => (mem_layer _ _).mp hy)
    (distinct_bits s j l hne) (retained_bits s j l)
    (disjoint_bits _ _ (by simp)) (disjoint_bits _ _ (by simp)) z
  simpa only [bits_card,free_pair s h hs j l hne,free_single s h,retained,width] using hh

theorem entropy_estimate (h : Fintype.card J = 2*s) (hs : 2 ≤ s) :
    ((↑(2*s : ℕ) : ℝ) * (2*s-1 : ℕ) * (↑(2^width s : ℕ) : ℝ) * (↑(2^width s : ℕ) : ℝ)) *
        Real.log (↑(2^retained s : ℕ) : ℝ) ≤
      ((layers J s (reps s)).card : ℝ)^2 * unionEntropy (layers J s (reps s)) := by
  simpa only [h] using entropy_lower (layers J s (reps s)) (primary s)
    (2^width s) (2^retained s) (by positivity) (by positivity)
    (primary_sub s) (primary_card s h) (primary_disjoint s) (union_fibers s h hs)

theorem layer_size_gap (h : Fintype.card J = 2*s) (hs : 2 ≤ s)
    (T : Finset J) (ht : 2 ≤ T.card) :
    (layer s (reps s) T).card ≤ 2^(width s - reps s) := by
  rw [layer_card]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_sub_of_add_le
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (free_gap s h hs T ht)

theorem extra_card (h : Fintype.card J = 2*s) (hs : 2 ≤ s) :
    (extra J s).card ≤ 2^width s := by
  apply le_trans (card_biUnion_le_card_mul _ _ (2^(width s - reps s))
    (fun t ht => layer_size_gap s h hs t (mem_filter.mp ht).2))
  apply le_trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
  rw [card_univ,Fintype.card_finset,h,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h₁ : 2*s ≤ reps s := by unfold reps; nlinarith
  have h₂ : reps s ≤ width s := width_lower s
  omega

theorem size_lower (h : Fintype.card J = 2*s) :
    2*s * 2^width s ≤ (layers J s (reps s)).card := by
  have hd : (↑(univ : Finset J) : Set J).PairwiseDisjoint (primary s) :=
    fun j _ l _ hj => primary_disjoint s j l hj
  have hx : univ.biUnion (primary s) ⊆ layers J s (reps s) :=
    biUnion_subset.mpr fun j _ => primary_sub s j
  simpa only [card_biUnion hd,primary_card s h,sum_const,card_univ,h,smul_eq_mul] using
    card_le_card hx

theorem layers_split {x : Finset (Ground J (reps s))} (hx : x ∈ layers J s (reps s)) :
    (∃ j : J, x ∈ primary s j) ∨ x ∈ extra J s := by
  obtain ⟨T,hT,hx⟩ := mem_biUnion.mp hx
  have hp := card_pos.mpr (mem_filter.mp hT).2
  by_cases ht : 2 ≤ T.card
  · exact Or.inr (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,ht⟩,hx⟩)
  obtain ⟨j,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  exact Or.inl ⟨j,hx⟩

theorem cover_size (h : Fintype.card J = 2*s) (hs : 2 ≤ s) (P : Finset J) :
    (P.biUnion (primary s) ∪ extra J s).card ≤ (P.card+1)*2^width s := by
  rw [Nat.succ_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (card_biUnion_le_card_mul P (primary s) _ (fun j _ => (primary_card s h j).le))
    (extra_card s h hs))

theorem size_upper (h : Fintype.card J = 2*s) (hs : 2 ≤ s) :
    (layers J s (reps s)).card ≤ (2*s+1) * 2^width s := by
  have hc := cover_size s h hs univ
  rw [card_univ,h] at hc
  apply le_trans _ hc
  apply card_le_card
  intro x hx
  rcases layers_split s hx with ⟨j,hj⟩ | he
  · exact mem_union_left _ (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
  · exact mem_union_right _ he

theorem few_positions (h : Fintype.card J = 2*s) (p : Ground J (reps s)) :
    ∃ P : Finset J, P.card ≤ s+1 ∧ ∀ j, ∀ x ∈ primary s j, p ∈ x → j ∈ P := by
  rcases p with i | ⟨⟨i,U⟩,r⟩
  · refine ⟨{i}, by simp, ?_⟩
    intro j x hx hp
    have hij := (tag _ _ hx i).mp hp
    simpa using (mem_singleton.mp hij).symm
  by_cases hu : U.card = s
  · refine ⟨insert i Uᶜ,(card_insert_le _ _).trans ?_,?_⟩
    · rw [card_compl,h,hu]
      omega
    intro j x hx hp
    have hh := (mem_layer _ _).mp hx
    have hi := hh.2 hp
    simp only [mem_union,data_forced,data_bits,singleton_subset_iff,mem_singleton] at hi
    simp only [mem_insert,mem_compl]
    exact hi.elim (fun h' => Or.inr h'.2) (fun h' => Or.inl h'.1.symm)
  · refine ⟨∅,by simp,?_⟩
    intro j x hx hp
    have hi := ((mem_layer _ _).mp hx).2 hp
    simp [hu] at hi

theorem degree_upper (h : Fintype.card J = 2*s) (hs : 2 ≤ s)
    (p : Ground J (reps s)) :
    ((layers J s (reps s)).filter fun x => p ∈ x).card ≤ (s+2) * 2^width s := by
  obtain ⟨P,hP,hj⟩ := few_positions s h p
  refine le_trans (card_le_card ?_) ((cover_size s h hs P).trans
    (Nat.mul_le_mul_right _ (by omega)))
  intro x hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  rcases layers_split s hx with ⟨j,hm⟩ | he
  · exact mem_union_left _ (mem_biUnion.mpr ⟨j,hj _ _ hm hp,hm⟩)
  · exact mem_union_right _ he

end Capped
