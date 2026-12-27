import Crossing

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

theorem subactive {U : Finset ι} (hu : U ⊆ S) (h : active J S) : active J U :=
  fun i hi => h i (hu hi)

theorem one_loss (hd : 0 < d) (h : robust J d S 1) : 2*d ≤ spent J S := by
  have hn := enough J d S hd h
  obtain ⟨i,hi,hm⟩ := S.exists_max_image (price J) (Finset.card_pos.mp (by omega))
  have hr := whole J d _ (remove J d S h hi)
  have hb := survivors J d _ hd hr (t := price J i) fun j hj => hm j (Finset.mem_of_mem_erase hj)
  rwa [erased J S hi] at hb

theorem equal_one (hd : 0 < d) (hp : active J S) (h : robust J d S 1) (he : spent J S = 2*d) :
    ∃ t, 0 < t ∧ t ∣ d ∧ ∀ i ∈ S, price J i = t := by
  have hn := enough J d S hd h
  obtain ⟨i,hi,hm⟩ := S.exists_max_image (price J) (Finset.card_pos.mp (by omega))
  have hr := whole J d _ (remove J d S h hi)
  obtain ⟨ht,hu⟩ := saturation J d (S.erase i) hd hr ((erased J S hi).trans he)
    (fun j hj => hm j (Finset.mem_of_mem_erase hj)) (subactive J S (Finset.erase_subset ..) hp)
  refine ⟨price J i,hp i hi,ht,fun j hj => ?_⟩
  by_cases e : j = i
  · rw [e]
  exact hu j (Finset.mem_erase.mpr ⟨e,hj⟩)

/-- The price of additional lost stations above the first. -/
theorem lower (hd : 0 < d) (hp : active J S) (r : ℕ) (h : robust J d S (r+1)) :
    2*d + r ≤ spent J S := by
  induction r generalizing S with
  | zero => exact one_loss J d S hd h
  | succ r ih =>
    have hn := enough J d S hd h
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show S.card > 0 by omega)
    have ha := ih _ (subactive J S (Finset.erase_subset ..) hp) (remove J d S h hi)
    have hb := hp i hi
    have hc := erased J S hi
    omega

theorem one_unit (hd : 0 < d) (hp : active J S) (r : ℕ) (h : robust J d S (r+2))
    (he : spent J S = 2*d + r + 1) : ∀ i ∈ S, price J i = 1 := by
  intro i hi
  have ha := lower J d _ hd (subactive J S (Finset.erase_subset ..) hp) r (remove J d S h hi)
  have hb := hp i hi
  have hc := erased J S hi
  omega

theorem uniform_size (hd : 0 < d) (hp : active J S) (r : ℕ) (h : robust J d S (r+1))
    (he : spent J S = 2*d + r) :
    ∃ t k, 0 < t ∧ 0 < k ∧ d = k*t ∧ S.card = 2*k+r ∧
      (r = 0 ∨ t = 1) ∧ ∀ i ∈ S, price J i = t := by
  cases r with
  | zero =>
    obtain ⟨t,ht,⟨k,hk⟩,hu⟩ := equal_one J d S hd hp h he
    rw [mul_comm] at hk
    have h₁ : S.card * t = 2*d := (Finset.sum_const_nat hu).symm.trans he
    rw [hk,← mul_assoc] at h₁
    exact ⟨t,k,ht,Nat.pos_of_ne_zero (by intro e; simp [e] at hk; omega),hk,
      Nat.eq_of_mul_eq_mul_right ht h₁,.inl rfl,hu⟩
  | succ r =>
    have hu := one_unit J d S hd hp r h he
    have hh : S.card * 1 = 2*d+(r+1) := (Finset.sum_const_nat hu).symm.trans he
    exact ⟨1,d,one_pos,hd,(mul_one d).symm,by simpa using hh,.inr rfl,hu⟩

end Herald
