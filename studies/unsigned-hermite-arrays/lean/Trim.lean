import Correction

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

variable {r : ℕ}

def peak (t : ℕ) := (∀ i ∈ S, price J i ≤ t) ∧ ∃ i ∈ S, price J i = t

theorem trimmed (hd : 0 < d) (h : robust J d S r) :
    ∃ (U : Finset ι) (t : ℕ), U ⊆ S ∧ separates J d U ∧ peak J U t ∧
      U.card + r = S.card ∧ spent J U + r*t ≤ spent J S := by
  induction r generalizing S with
  | zero =>
    have hn := enough J d S hd h
    obtain ⟨i,hi,hm⟩ := S.exists_max_image (price J) (Finset.card_pos.mp hn)
    exact ⟨S,_,Finset.Subset.refl _,whole J d S h,⟨hm,i,hi,rfl⟩,rfl,by simp⟩
  | succ r ih =>
    have hn := enough J d S hd h
    obtain ⟨i,hi,hm⟩ := S.exists_max_image (price J) (Finset.card_pos.mp (by omega))
    obtain ⟨U,t,hu,ha,hp,he,hl⟩ := ih _ (remove J d S h hi)
    have h₁ := Finset.card_erase_add_one hi
    have h₂ := erased J S hi
    refine ⟨U,t,hu.trans (Finset.erase_subset ..),ha,hp,by omega,?_⟩
    obtain ⟨j,hj,rfl⟩ := hp.2
    have h₃ := hm j (Finset.mem_of_mem_erase (hu hj))
    rw [Nat.succ_mul]
    omega

theorem peak_pos {t : ℕ} (hp : active J S) (h : peak J S t) : 0 < t := by
  obtain ⟨i,hi,rfl⟩ := h.2
  exact hp i hi

theorem crossing_count {t k : ℕ} (hk : k*t < d) (h : separates J d S)
    (hc : ∀ i ∈ S, price J i ≤ t) : 2*k < S.card := by
  by_contra! hn
  obtain ⟨A,ha,he⟩ := Finset.exists_subset_card_eq (min_le_right k S.card)
  have hb (U : Finset ι) (hu : U ⊆ S) (he' : U.card ≤ k) : spent J U < d :=
    lt_of_le_of_lt ((cap J U (t := t) fun i hi => hc i (hu hi)).trans
      (Nat.mul_le_mul_right t he')) hk
  have hw := price_test J d S h ha (hb A ha (by omega))
  exact hw.not_gt (hb _ Finset.sdiff_subset (by rw [Finset.card_sdiff_of_subset ha]; omega))

theorem tradeoff (hd : 0 < d) (hp : active J S) (h : robust J d S (r+1)) :
    ∃ t k : ℕ, 0 < t ∧ 0 < k ∧ d ≤ k*t ∧
      2*k+r ≤ S.card ∧ 2*d+r*t ≤ spent J S := by
  obtain ⟨U,t,hu,ha,hm,he,hl⟩ := trimmed J d S hd h
  have ht := peak_pos J U (subactive J S hu hp) hm
  let k := (d-1)/t
  have hk : k*t < d := (Nat.div_mul_le_self _ _).trans_lt (by omega)
  have hv := crossing_count J d U hk ha hm.1
  have hw := survivors J d U hd ha hm.1
  rw [Nat.succ_mul] at hl
  refine ⟨t,k+1,ht,by omega,?_,by omega,by omega⟩
  have hq : d-1 < (k+1)*t := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self k)
  omega

end Herald
