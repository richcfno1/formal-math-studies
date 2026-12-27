import Budget

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

variable {t : ℕ}

theorem cross (hd : 0 < d) (h : d ≤ spent J S) (hc : ∀ i ∈ S, price J i ≤ t) :
    ∃ A ⊆ S, spent J A < d ∧ d ≤ spent J A + t := by
  induction S using Finset.induction_on with
  | empty => simp [spent] at h; omega
  | @insert i S hi ih =>
    by_cases e : d ≤ spent J S
    · obtain ⟨A,hA,hu,hv⟩ := ih e fun j hj => hc j (Finset.mem_insert_of_mem hj)
      exact ⟨A,hA.trans (Finset.subset_insert ..),hu,hv⟩
    have hp := hc i (Finset.mem_insert_self ..)
    rw [spent,Finset.sum_insert hi] at h
    exact ⟨S,Finset.subset_insert ..,lt_of_not_ge e,by unfold spent; omega⟩

theorem survivors (hd : 0 < d) (h : separates J d S) (hc : ∀ i ∈ S, price J i ≤ t) :
    2*d ≤ spent J S + t := by
  obtain ⟨A,hA,ha,hb⟩ := cross J d S hd ((need J d S h).trans (cost_bound J S)) hc
  have ht := price_test J d S h hA ha
  have hs := cost_diff J S hA
  omega

theorem narrowed (h : separates J d S) (he : spent J S + t ≤ 2*d)
    {A : Finset ι} (ha : A ⊆ S) (hs : spent J A < d) : spent J A + t ≤ d := by
  have ht := price_test J d S h ha hs
  have hw := cost_diff J S ha
  omega

theorem complement_large (h : separates J d S) (he : spent J S + t ≤ 2*d)
    (hc : ∀ i ∈ S, price J i ≤ t) (hp : active J S)
    {A : Finset ι} (ha : A ⊆ S) (hs : spent J A + t = d) :
    ∀ i ∈ S \ A, price J i = t := by
  intro i hi
  obtain ⟨hi,hni⟩ := Finset.mem_sdiff.mp hi
  by_contra hn
  have h₁ := lt_of_le_of_ne (hc i hi) hn
  have e : spent J (insert i A) = price J i + spent J A := Finset.sum_insert hni
  have h₂ := narrowed J d S h he (Finset.insert_subset hi ha) (by omega)
  have h₃ := hp i hi
  omega

theorem saturation (hd : 0 < d) (h : separates J d S) (he : spent J S + t = 2*d)
    (hc : ∀ i ∈ S, price J i ≤ t) (hp : active J S) :
    t ∣ d ∧ ∀ i ∈ S, price J i = t := by
  obtain ⟨A,hA,ha,hb⟩ := cross J d S hd ((need J d S h).trans (cost_bound J S)) hc
  have eq := le_antisymm (narrowed J d S h he.le hA ha) hb
  have hB := complement_large J d S h he.le hc hp hA eq
  have hsum := cost_diff J S hA
  have hval : spent J (S \ A) = d := by omega
  have hei : spent J (S \ A) = (S \ A).card * t := Finset.sum_const_nat hB
  refine ⟨⟨(S \ A).card,by rw [mul_comm,← hei,hval]⟩,?_⟩
  have hn : (S \ A).Nonempty := by
    by_contra! e
    rw [e] at hval
    simp [spent] at hval
    omega
  obtain ⟨j,hj⟩ := hn
  have he' := erased J (S \ A) hj
  rw [hB j hj,hval] at he'
  have hh := complement_large J d S h he.le hc hp
    ((Finset.erase_subset j (S \ A)).trans Finset.sdiff_subset) he'
  intro i hi
  by_cases hi' : i ∈ S \ A
  · exact hB i hi'
  exact hh i (Finset.mem_sdiff.mpr ⟨hi,fun x => hi' (Finset.mem_of_mem_erase x)⟩)

end Herald
