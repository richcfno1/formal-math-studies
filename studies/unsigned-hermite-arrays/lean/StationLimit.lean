import FiniteRadius

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

variable {r k t : ℕ}

/-- Under a site cap, the ceiling of the average per required group
forces a stronger price bound than the unconstrained one. -/
theorem limited (hd : 0 < d) (hp : active J S) (h : robust J d S (r+1))
    (hc : S.card ≤ 2*k+r) (ht : k*(t-1) < d) :
    2*d+r*t ≤ spent J S := by
  obtain ⟨u,l,_,_,hu,hn,hs⟩ := tradeoff J d S hd hp h
  have he : t ≤ u := by
    by_contra! hn'
    exact ht.not_ge (hu.trans (Nat.mul_le_mul (by omega : l ≤ k) (by omega)))
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left r he) _).trans hs

theorem individual (hd : 0 < d) (hp : active J S) (h : robust J d S (r+2))
    (hc : S.card ≤ 2*k+r+1) (ht : k*(t-1) < d) (he : spent J S = 2*d+(r+1)*t) :
    ∀ i ∈ S, price J i ≤ t := by
  intro i hi
  have ha := Finset.card_erase_add_one hi
  have hu := limited J d (S.erase i) hd (subactive J S (Finset.erase_subset ..) hp)
    (remove J d S h hi) (by omega : (S.erase i).card ≤ 2*k+r) ht
  have hz := erased J S hi
  rw [Nat.succ_mul r t] at he
  omega

theorem flat_cost (ht : 0 < t) (hn : S.card ≤ k)
    (hu : ∀ i ∈ S, price J i ≤ t) (he : spent J S = k*t) :
    S.card = k ∧ ∀ i ∈ S, price J i = t := by
  have hs : S.card = k := le_antisymm hn
    (Nat.le_of_mul_le_mul_right (he.ge.trans (cap J S hu)) ht)
  refine ⟨hs,fun i hi => ?_⟩
  have ha := cap J (S.erase i) fun j hj => hu j (Finset.mem_of_mem_erase hj)
  have hv : k*t = (S.erase i).card*t + t := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Finset.card_erase_add_one hi,hs]
  have hn' := erased J S hi
  have he' := hu i hi
  omega

theorem limited_equality (hk : 0 < k) (ht : 0 < t) (hp : active J S)
    (hc : S.card ≤ 2*k+r+1) :
    robust J (k*t) S (r+2) ∧ spent J S = 2*(k*t)+(r+1)*t ↔
      S.card = 2*k+r+1 ∧ (∀ i ∈ S, price J i = t) ∧ (k = 1 ∨ fresh J S) := by
  have he : k*(t-1) < k*t := Nat.mul_lt_mul_of_pos_left (by omega) hk
  constructor
  · rintro ⟨h,hw⟩
    have h₁ := individual J _ S (Nat.mul_pos hk ht) hp h hc he hw
    obtain ⟨hn,hu⟩ := flat_cost J S ht hc h₁ (by rw [hw]; ring)
    refine ⟨hn,hu,?_⟩
    by_cases hl : k = 1
    · exact Or.inl hl
    exact Or.inr (necessary J _ S ht rfl (by omega : S.card+1 = 2*k+(r+2)) h₁ h (by omega))
  rintro ⟨hn,hu,hf⟩
  exact ⟨sufficient J _ S hk rfl (by omega) hu hf,
    by rw [spent,Finset.sum_const_nat hu,hn]; ring⟩

end Herald
