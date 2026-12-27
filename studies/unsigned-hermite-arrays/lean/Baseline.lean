import StationLimit

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

theorem bare_lower (h : separates J d S) : d ≤ spent J S :=
  (need J d S h).trans (cost_bound J S)

theorem indivisible (h : separates J d S) (hp : active J S) (he : spent J S = d) :
    S.card ≤ 1 := by
  by_contra! hn
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have ha := Finset.card_erase_add_one hi
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (S.erase i).card by omega)
  have h₁ := hp i hi
  have h₂ := (hp j (Finset.mem_of_mem_erase hj)).trans_le
    ((price_le J _ j hj).trans (cost_bound J _))
  have hb := erased J S hi
  have hc := price_test J d S h (Finset.singleton_subset_iff.mpr hi)
    (by simp [spent]; omega)
  rw [← Finset.erase_eq] at hc
  omega

theorem bare_optimum (hd : 0 < d) :
    IsLeast {n | ∃ J' : ℕ → Station, ∃ U, active J' U ∧
      robust J' d U 0 ∧ spent J' U = n} d := by
  constructor
  · have he := build 1 d 0 one_pos
    rw [one_mul] at he
    exact ⟨_,_,fun i _ => by rw [regular_cost]; exact hd,he,by simp [spent,regular_cost]⟩
  rintro _ ⟨K,U,_,h,rfl⟩
  exact bare_lower K d U (whole K d U h)

end Herald
