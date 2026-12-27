import Amplification

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

variable (ε : ι → ℝ)

theorem must_span {R : ℝ} (he : ∀ i ∈ S, 0 ≤ ε i) (h : controls J d S ε R) :
    d ≤ reach J S := by
  by_contra! hl
  let u := kernel (cover J S)
  let p := C (R+1) * u
  have hd : p.natDegree < d := (natDegree_C_mul_le _ u).trans_lt
    ((exact_degree _).trans_lt hl)
  have hs (i : ι) (hi : i ∈ S) : small (J i) p (ε i) := by
    intro a k hk
    have hv : (taylor a u).coeff k = 0 := all_muted J S i hi a k hk
    unfold display p
    rw [taylor_mul,taylor_C,coeff_C_mul,hv,mul_zero,abs_zero]
    exact he i hi
  have hc := h p hd hs u.natDegree
  have hm : u.Monic := monic_multisetProd_X_sub_C _
  unfold p at hc
  rw [coeff_C_mul,← leadingCoeff,hm,mul_one] at hc
  linarith only [le_abs_self (R+1),hc]

theorem linear_iff (he : ∀ i ∈ S, 0 ≤ ε i) :
    (∃ R, 0 ≤ R ∧ controls J d S ε R) ↔ d ≤ reach J S := by
  refine ⟨?_,controlled J d S ε⟩
  rintro ⟨_,_,h⟩
  exact must_span J d S ε he h

theorem uniform_radius :
    ∃ R, 0 ≤ R ∧ ∀ U ⊆ S, d ≤ reach J U → controls J d U ε R := by
  have hc (U : Finset ι) : ∃ R, 0 ≤ R ∧ (d ≤ reach J U → controls J d U ε R) := by
    by_cases hh : d ≤ reach J U
    · obtain ⟨R,hr,h⟩ := controlled J d U ε hh
      exact ⟨R,hr,fun _ => h⟩
    exact ⟨0,le_rfl,fun e => False.elim (hh e)⟩
  choose f hf using hc
  refine ⟨∑ U ∈ S.powerset, f U,Finset.sum_nonneg (fun U _ => (hf U).1),?_⟩
  intro U hu h
  exact controls_mono J d U ε ((hf U).2 h)
    (Finset.single_le_sum (fun A _ => (hf A).1) (Finset.mem_powerset.mpr hu))

theorem finite_iff (he : ∀ i ∈ S, 0 ≤ ε i) (r e : ℕ) :
    (∃ R, 0 ≤ R ∧ stable J d S ε R r e) ↔ recover J d S r e := by
  rw [correction]
  constructor
  · rintro ⟨R,_,h⟩ D hD hd
    rw [complement]
    intro T ht hu
    have hs : ∀ U ⊆ S, ∀ i ∈ U, 0 ≤ ε i := fun _ hf i hi => he i (hf hi)
    rcases (stability J d S ε R r e he).mp h D hD hd T ht with a|b
    · exact False.elim (hu.not_ge (must_span J d T ε (hs _ (ht.trans Finset.sdiff_subset)) a))
    exact must_span J d _ ε (hs _ (Finset.sdiff_subset.trans Finset.sdiff_subset)) b
  intro h
  obtain ⟨R,hn,hr⟩ := uniform_radius J d S ε
  refine ⟨R,hn,(stability J d S ε R r e he).mpr ?_⟩
  intro D hD hd T ht
  rcases lt_or_ge (reach J T) d with hu|hu
  · exact Or.inr (hr _ (Finset.sdiff_subset.trans Finset.sdiff_subset)
      ((complement J d _).mp (h D hD hd) T ht hu))
  exact Or.inl (hr _ (ht.trans Finset.sdiff_subset) hu)

end Herald
