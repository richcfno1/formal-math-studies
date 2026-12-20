import Kay

noncomputable section
namespace Kaprekar
open Finset


variable {u : Triple} {i : Index} {x : ℕ}

theorem stationary (h : Good u) (e : move u=u) : u.a=2*u.c ∧ u.b=2*u.c := by
  obtain ⟨a,b,c⟩ := u
  have t := h.branch
  rw [e] at t
  simp only [Good] at h
  simp only [branch,out,Triple.mk.injEq] at t
  simp only
  omega

theorem fixed_regular (i : Index) :
    (∃ x, Member i x ∧ T i.size x=x) ↔
      ∃ s t : ℕ, 0<s ∧ 0<t ∧ i=⟨s,2*t,2*t,2*t,t+s⟩ := by
  constructor
  · rintro ⟨x,h,e⟩
    have f := T_idx i.size x 1
    rw [Function.iterate_one,Function.iterate_one,e,h.2.1] at f
    obtain ⟨s,k,u,p,g,rfl⟩ := (classification _).mp h.reg
    have q : 0 < 2^k := by positivity
    have y := transition p q g
    have b := (packed_inj s q) (y.symm.trans f.symm)
    obtain ⟨t,v⟩ := stationary g b
    refine ⟨s,2^k*u.c,p,Nat.mul_pos q g.2.2.1,?_⟩
    simp only [packed,t,v,mul_left_comm]
  rintro ⟨s,t,p,q,rfl⟩
  have u : Good ⟨2,2,1⟩ := by unfold Good; decide
  obtain ⟨x,g⟩ := (packed_cycle u p q).member
  have v : Function.minimalPeriod move ⟨2,2,1⟩=1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr rfl
  have z := g.period.trans (period_pack u p q)
  rw [v,Function.minimalPeriod_eq_one_iff_isFixedPt] at z
  have l : packed s t ⟨2,2,1⟩ = ⟨s,2*t,2*t,2*t,t+s⟩ := by simp [packed,mul_comm]
  rw [← l]
  exact ⟨x,g,z⟩

theorem exact_length {m : ℕ} (p : 0<m) (t : move^[m] u=u)
    (q : ∀ j, 0<j → j<m → move^[j] u≠u) :
    Function.minimalPeriod move u=m := by
  have z : Function.IsPeriodicPt move m u := t
  exact le_antisymm (z.minimalPeriod_le p) (le_of_not_gt fun v =>
    q _ (z.minimalPeriod_pos p) v Function.iterate_minimalPeriod)

theorem periods :
    Function.minimalPeriod move ⟨2,2,15⟩=6 ∧
    Function.minimalPeriod move ⟨2,12,5⟩=3 ∧
    Function.minimalPeriod move ⟨2,6,11⟩=2 := by
  refine ⟨exact_length (by decide) rfl ?_,exact_length (by decide) rfl ?_,
    exact_length (by decide) rfl ?_⟩
  · intro j a b
    rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro j a b
    rcases (show j=1 ∨ j=2 by omega) with rfl|rfl <;> decide
  intro j a b
  rw [show j=1 by omega]
  decide

end Kaprekar
