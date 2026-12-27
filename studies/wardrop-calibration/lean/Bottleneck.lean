import Portfolio
import Mathlib.Tactic.Choose

/-!
# Every jointly optimal calibration

A binding term fixes the common multiplier at one. The acceptance
set at the optimum therefore factors into separate scalar tests.
-/

noncomputable section
namespace Wardrop
variable {J : Type*} {d : J → ℕ} {l u t c : J → ℝ} {h p β : ℝ}

def capacities (d : J → ℕ) (h : ℝ) (l c : J → ℝ) : Option J → ℝ
  | none => h
  | some j => dual (d j) (1+l j*c j)

theorem binding_power {m : ℕ} {L U C T : ℝ} (hd : 0 < m) (hb : Band h L U)
    (hc : Cross m L U C) (hp : 0 < p) (hp' : p ≤ 1) (ht : 0 ≤ T)
    (hh : dual m (1+L*C) ≤ p*h) (hl : dual m (1+L*C) ≤ dual m (p*(1+L*T)))
    (hu : dual m (1+L*C) ≤ dual m (p*(1+U*T))) : p = 1 ∧ T = C := by
  have hrs := (robust_iff hd hb ht).mpr ⟨p,hp,hp',hh,hl,hu⟩
  have he := (gain_unique hd hb hc (fixed_cap hd hb hrs)).mp hrs
  subst T
  refine ⟨hp'.eq_of_not_lt ?_,rfl⟩
  intro hp''
  have hL := add_pos one_pos (mul_pos hb.2.2.1 hc.1)
  exact hl.not_gt (dual_up hd (mul_pos hp hL).le (mul_lt_of_lt_one_left hL hp'') hc.2.1)

theorem bottleneck_iff [Fintype J] (hc : Collection d h l u)
    (he : ∀ j, Cross (d j) (l j) (u j) (c j))
    (hb : β = h ∨ ∃ j, β = dual (d j) (1+l j*c j)) :
    Joint d h l u t β ↔
      β ≤ h ∧ ∀ j, 0 ≤ t j ∧ β ≤ dual (d j) (1+l j*t j) ∧ β ≤ dual (d j) (1+u j*t j) := by
  constructor
  · intro hr
    obtain ⟨p,hp,hp',hh,ht⟩ := common_necessary hc hr
    have heq : p = 1 := by
      rcases hb with rfl|⟨j,rfl⟩
      · exact hp'.eq_of_not_lt (fun hlt => hh.not_gt (mul_lt_of_lt_one_left hc.1 hlt))
      exact (binding_power (hc.2.2.1 j) (member_band hc j) (he j) hp hp'
        (hr.1 j) hh (ht j).1 (ht j).2).1
    subst p
    exact ⟨by simpa using hh,fun j => ⟨hr.1 j,by simpa using ht j⟩⟩
  rintro ⟨hh,ht⟩
  exact common_sufficient hc (fun j => (ht j).1) one_pos le_rfl (by simpa)
    (fun j => by simpa using (ht j).2)

theorem joint_optimum [Fintype J] (hc : Collection d h l u)
    (he : ∀ j, Cross (d j) (l j) (u j) (c j)) :
    ∃ i : Option J, let β := capacities d h l c i
      (∀ j, β ≤ capacities d h l c j) ∧ Joint d h l u c β ∧
      IsGreatest {γ | ∃ t, Joint d h l u t γ} β ∧
      ∀ t, Joint d h l u t β ↔
        ∀ j, 0 ≤ t j ∧ β ≤ dual (d j) (1+l j*t j) ∧ β ≤ dual (d j) (1+u j*t j) := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (capacities d h l c) Finset.univ_nonempty
  let β := capacities d h l c i
  have hm (j) : β ≤ capacities d h l c j := hi j (Finset.mem_univ j)
  have hb : β = h ∨ ∃ j, β = dual (d j) (1+l j*c j) := by
    cases i with
    | none => exact Or.inl rfl
    | some j => exact Or.inr ⟨j,rfl⟩
  have ha : β ≤ h := hm none
  have hopt : Joint d h l u c β := (bottleneck_iff hc he hb).mpr
    ⟨ha,fun j => ⟨(he j).1.le,hm (some j),(hm (some j)).trans_eq (he j).2.2.2⟩⟩
  refine ⟨i,hm,hopt,⟨⟨c,hopt⟩,?_⟩,fun t => ?_⟩
  · intro γ hγ
    have h := (independent_gains hc he).mp hγ
    cases i with
    | none => exact h.1
    | some j => exact h.2 j
  exact (bottleneck_iff hc he hb).trans (and_iff_right ha)

theorem collection_cross (hc : Collection d h l u) :
    ∃ c : J → ℝ, ∀ j, Cross (d j) (l j) (u j) (c j) :=
  by
    choose c he using (fun j => cross_exists (hc.2.2.1 j) (hc.2.2.2 j).1 (hc.2.2.2 j).2)
    exact ⟨c,he⟩

end Wardrop
