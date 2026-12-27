import Overlap

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

variable {k t r : ℕ}

def dense (k : ℕ) := ∀ A ⊆ S, k ≤ A.card → d ≤ reach J A

theorem packing (h : dense J d S k) (hc : 2*k+r ≤ S.card+1) : robust J d S r := by
  intro D hD hd
  rw [complement]
  intro A ha he
  have hs := Finset.card_sdiff_of_subset hD
  have hu := Finset.card_sdiff_of_subset ha
  have h₁ : A.card < k :=
    lt_of_not_ge fun hw => he.not_ge (h A (ha.trans Finset.sdiff_subset) hw)
  exact h _ (Finset.sdiff_subset.trans Finset.sdiff_subset) (by omega)

theorem sufficient (hk : 0 < k) (he : d = k*t) (hc : 2*k+r ≤ S.card+1)
    (hu : ∀ i ∈ S, price J i = t) (hf : k = 1 ∨ fresh J S) : robust J d S r := by
  refine packing J d S (k := k) ?_ hc
  intro A ha hA
  rcases hf with hk'|hf
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (hk.trans_le hA)
    rw [he,hk',one_mul,← hu i (ha hi)]
    exact price_le J A i hi
  rw [no_overlap _ _ (fresh_sub J S hf ha),spent,Finset.sum_const_nat
    (fun i hi => hu i (ha hi)),he]
  exact Nat.mul_le_mul_right _ hA

theorem minimal_subset (ht : 0 < t) (he : d = k*t) (hc : S.card+1 = 2*k+r)
    (hu : ∀ i ∈ S, price J i ≤ t) (h : robust J d S r)
    {A : Finset ι} (ha : A ⊆ S) (heq : A.card = k) : d ≤ reach J A := by
  by_cases hk : k = 0
  · simp [he,hk]
  have hs := Finset.card_sdiff_of_subset ha
  obtain ⟨D,hD,hd⟩ := Finset.exists_subset_card_eq (show r ≤ (S \ A).card by omega)
  have hd' := hD.trans Finset.sdiff_subset
  have he' : A ⊆ S \ D := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨ha hi,fun e => (Finset.mem_sdiff.mp (hD e)).2 hi⟩
  by_contra! hf
  have hb := (complement J d _).mp (h D hd' hd.le) _ he' hf
  have hq := hb.trans ((cost_bound J _).trans
    (cap J _ (t := t) fun i hi => hu i (Finset.sdiff_subset (Finset.sdiff_subset hi))))
  have hv := Finset.card_sdiff_of_subset hd'
  have hw := Finset.card_sdiff_of_subset he'
  exact (Nat.mul_lt_mul_of_pos_right (show ((S \ D) \ A).card < k by omega) ht).not_ge
    (he ▸ hq)

theorem necessary (ht : 0 < t) (he : d = k*t) (hc : S.card+1 = 2*k+r)
    (hu : ∀ i ∈ S, price J i ≤ t) (h : robust J d S r) (hk : 2 ≤ k) : fresh J S := by
  intro i hi j hj hn
  have hp := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have hl : ({i,j} : Finset ι).card ≤ k := by simp [hn,hk]
  obtain ⟨A,hA,ha,heq⟩ := Finset.exists_subsuperset_card_eq hp hl (by omega)
  have hf := minimal_subset J d S ht he hc hu h ha heq
  have he' : reach J A = spent J A := le_antisymm (cost_bound J A)
    ((cap J A (fun a hx => hu a (ha hx))).trans (by rwa [heq,← he]))
  exact distinct J A he' i (hA (by simp)) j (hA (by simp)) hn

end Herald
