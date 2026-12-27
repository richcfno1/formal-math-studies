import Baseline

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

def minimumBudget (d r e : ℕ) := if r+2*e = 0 then d else 2*d+(r+2*e-1)

theorem resource_law (hd : 0 < d) (r e : ℕ) :
    IsLeast {n | ∃ J' : ℕ → Station, ∃ U, active J' U ∧
      recover J' d U r e ∧ spent J' U = n} (minimumBudget d r e) := by
  simp only [correction,minimumBudget]
  cases r+2*e with
  | zero => exact bare_optimum d hd
  | succ a => simpa using optimum d hd a

theorem optimal_design (hd : 0 < d) (hp : active J S) {r e : ℕ} (h : 0 < r+2*e) :
    recover J d S r e ∧ spent J S = minimumBudget d r e ↔
      perfect J d S (r+2*e-1) := by
  rw [correction,minimumBudget,ite_eq_right h.ne']
  have ht := rigidity J d S hd hp (r+2*e-1)
  rwa [Nat.sub_add_cancel h] at ht

theorem noisy_design (hd : 0 < d) (hp : active J S) {r e : ℕ} (h : 0 < r+2*e)
    (ε : ι → ℝ) (he : ∀ i ∈ S, 0 ≤ ε i) :
    (∃ R, 0 ≤ R ∧ stable J d S ε R r e) ∧ spent J S = minimumBudget d r e ↔
      perfect J d S (r+2*e-1) := by
  rw [finite_iff _ _ _ _ he,optimal_design J d S hd hp h]

theorem fixed_limit (k t m : ℕ) (hk : 0 < k) (ht : 0 < t) :
    IsLeast {n | ∃ J' : ℕ → Station, ∃ U : Finset ℕ,
      U.card ≤ 2*k+m ∧ active J' U ∧ robust J' (k*t) U (m+1) ∧ spent J' U = n}
      (2*(k*t)+m*t) := by
  constructor
  · obtain ⟨ha,hr,he⟩ := quote k t m 0 hk ht
    exact ⟨_,_,by simp,ha,hr,by simpa [bill] using he⟩
  rintro _ ⟨F,U,hc,hp,hr,rfl⟩
  exact limited F _ U (Nat.mul_pos hk ht) hp hr hc (Nat.mul_lt_mul_of_pos_left (by omega) hk)

end Herald
