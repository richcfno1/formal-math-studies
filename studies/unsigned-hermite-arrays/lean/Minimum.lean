import Critical

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

def perfect (r : ℕ) :=
  ∃ t k, 0 < t ∧ 0 < k ∧ d = k*t ∧ S.card = 2*k+r ∧
    (r = 0 ∨ t = 1) ∧ (∀ i ∈ S, price J i = t) ∧ (k = 1 ∨ fresh J S)

theorem rigidity (hd : 0 < d) (hp : active J S) (r : ℕ) :
    robust J d S (r+1) ∧ spent J S = 2*d+r ↔ perfect J d S r := by
  constructor
  · rintro ⟨h,he⟩
    obtain ⟨t,k,ht,hk,hd',hc,hr,hu⟩ := uniform_size J d S hd hp r h he
    refine ⟨t,k,ht,hk,hd',hc,hr,hu,?_⟩
    rcases Nat.eq_or_lt_of_le (show 1 ≤ k by omega) with heq|hl
    · exact Or.inl heq.symm
    exact Or.inr (necessary J d S ht hd' (by omega : S.card+1 = 2*k+(r+1))
      (fun i hi => (hu i hi).le) h hl)
  rintro ⟨t,k,_,hk,hd',hc,hr,hu,hf⟩
  refine ⟨sufficient J d S hk hd' (by omega) hu hf,?_⟩
  rw [spent,Finset.sum_const_nat hu,hc,hd',add_mul,← mul_assoc]
  rcases hr with h|h <;> simp [h,mul_assoc]

def regular (t : ℕ) (i : ℕ) : Station := Multiset.replicate t (i:ℝ)

theorem regular_cost (t i : ℕ) : price (regular t) i = t := by simp [price,regular]

theorem regular_fresh (t : ℕ) (U : Finset ℕ) : fresh (regular t) U := by
  intro i _ j _ h
  refine Multiset.disjoint_iff_ne.mpr fun a ha b hb => ?_
  have he := (Multiset.mem_replicate.mp ha).2
  have he' := (Multiset.mem_replicate.mp hb).2
  simpa [he,he'] using (show (i:ℝ) ≠ j by exact_mod_cast h)

theorem build (k t r : ℕ) (hk : 0 < k) :
    robust (regular t) (k*t) (Finset.range (2*k+r-1)) r := by
  exact sufficient _ _ _ hk rfl (by rw [Finset.card_range]; omega)
    (fun i _ => regular_cost t i) (.inr (regular_fresh _ _))

theorem attain (hd : 0 < d) (r : ℕ) :
    ∃ J' : ℕ → Station, ∃ U, active J' U ∧ robust J' d U (r+1) ∧ spent J' U = 2*d+r := by
  have h := build d 1 (r+1) hd
  rw [mul_one,show 2*d+(r+1)-1=2*d+r by omega] at h
  exact ⟨_,_,fun i _ => by rw [regular_cost]; exact one_pos,h,
    by simp [spent,regular_cost]⟩

theorem optimum (hd : 0 < d) (r : ℕ) :
    IsLeast {n | ∃ J' : ℕ → Station, ∃ U, active J' U ∧
      robust J' d U (r+1) ∧ spent J' U = n} (2*d+r) := by
  refine ⟨attain d hd r,?_⟩
  rintro _ ⟨J',U,hp,h,rfl⟩
  exact lower J' d U hd hp r h

end Herald
