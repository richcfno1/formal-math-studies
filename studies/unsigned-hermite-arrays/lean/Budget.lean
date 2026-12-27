import Separation

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

def price (i : ι) := (J i).card
def spent := ∑ i ∈ S, price J i

def robust (r : ℕ) := ∀ D ⊆ S, D.card ≤ r → separates J d (S \ D)

def active := ∀ i ∈ S, 0 < price J i

theorem reach_empty : reach J ∅ = 0 := by
  rw [reach,cover,Finset.sup_empty]
  rfl

theorem joined (A B : Finset ι) : reach J (A ∪ B) ≤ reach J A + reach J B := by
  unfold reach cover
  rw [Finset.sup_union]
  exact (Multiset.card_le_card (Multiset.union_le_add _ _)).trans_eq (Multiset.card_add ..)

theorem singleton (i : ι) : reach J {i} = price J i := by simp [reach,cover,price]

theorem price_le (i : ι) (hi : i ∈ S) : price J i ≤ reach J S :=
  Multiset.card_le_card (Finset.le_sup (f := J) hi)

theorem cost_bound : reach J S ≤ spent J S := by
  induction S using Finset.induction_on with
  | empty => simp [reach_empty,spent]
  | @insert i S hi ih =>
    have h := joined J {i} S
    rw [singleton,Finset.singleton_union] at h
    exact h.trans (by rw [spent,Finset.sum_insert hi]; exact Nat.add_le_add_left ih _)

theorem cost_diff {A : Finset ι} (ha : A ⊆ S) :
    spent J (S \ A) + spent J A = spent J S := Finset.sum_sdiff ha

theorem cap {t : ℕ} (h : ∀ i ∈ S, price J i ≤ t) : spent J S ≤ S.card*t :=
  (Finset.sum_le_sum h).trans_eq (by simp)

theorem need (h : separates J d S) : d ≤ reach J S := by
  by_contra! hu
  exact defeat J d S (Finset.subset_union_left) hu hu h

theorem price_test (h : separates J d S) {A : Finset ι} (ha : A ⊆ S)
    (hs : spent J A < d) : d ≤ spent J (S \ A) :=
  ((complement J d S).mp h A ha ((cost_bound J A).trans_lt hs)).trans (cost_bound J _)

theorem whole {r : ℕ} (h : robust J d S r) : separates J d S := by
  simpa using h ∅ (Finset.empty_subset _) (Nat.zero_le _)

theorem enough {r : ℕ} (hd : 0 < d) (h : robust J d S r) : r < S.card := by
  by_contra! ha
  have hn := need J d (S \ S) (h S (Finset.Subset.refl _) ha)
  rw [Finset.sdiff_self,reach_empty] at hn
  omega

theorem remove {r : ℕ} (h : robust J d S (r+1)) {i : ι} (hi : i ∈ S) :
    robust J d (S.erase i) r := by
  intro D hD hd
  have ha := h (insert i D)
    (Finset.insert_subset hi (hD.trans (Finset.erase_subset _ _)))
    ((Finset.card_insert_le ..).trans (Nat.succ_le_succ hd))
  rwa [show S \ insert i D = S.erase i \ D by ext; simp; tauto] at ha

theorem erased {i : ι} (hi : i ∈ S) :
    spent J (S.erase i) + price J i = spent J S :=
  Finset.sum_erase_add _ _ hi

end Herald
