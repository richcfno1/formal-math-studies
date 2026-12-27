import Region

/-!
# Simultaneous calibration of many power terms

The gain on each term is chosen separately, but all certificates
must share one multiplier because they control the same equilibrium.
-/

noncomputable section
namespace Wardrop
variable {J : Type*} {d : J → ℕ} {l u t c : J → ℝ} {h p β : ℝ}

def Collection (d : J → ℕ) (h : ℝ) (l u : J → ℝ) : Prop :=
  0 < h ∧ h ≤ 1 ∧ (∀ j, 0 < d j) ∧ ∀ j, 0 < l j ∧ l j < u j

def allDegrees (d : J → ℕ) : Bool ⊕ (J × Bool) → ℕ
  | .inl _ => 0
  | .inr (j,_) => d j

def allMult (h : ℝ) (l u t : J → ℝ) : Bool ⊕ (J × Bool) → ℝ
  | .inl false => 1
  | .inl true => h
  | .inr (j,false) => 1+l j*t j
  | .inr (j,true) => 1+u j*t j

def Joint (d : J → ℕ) (h : ℝ) (l u t : J → ℝ) (β : ℝ) : Prop :=
  (∀ j, 0 ≤ t j) ∧ Safe (allDegrees d) (allMult h l u t) β

def Tests (d : J → ℕ) (l u t : J → ℝ) (p β : ℝ) : Prop :=
  ∀ j, β ≤ dual (d j) (p*(1+l j*t j)) ∧ β ≤ dual (d j) (p*(1+u j*t j))

theorem member_band (hc : Collection d h l u) (j : J) : Band h (l j) (u j) :=
  ⟨hc.1,hc.2.1,hc.2.2.2 j⟩

theorem joint_catalog (hc : Collection d h l u) (ht : ∀ j, 0 ≤ t j) :
    Catalog (allDegrees d) (allMult h l u t) := by
  refine ⟨?_,?_,.inl false,rfl,rfl⟩
  · rintro ((_ | _) | ⟨j,(_ | _)⟩)
    · exact one_pos
    · exact hc.1
    · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hc.2.2.2 j).1.le (ht j))
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg
      ((hc.2.2.2 j).1.trans (hc.2.2.2 j).2).le (ht j))
  rintro ((_ | _) | ⟨j,e⟩) h0
  · exact le_rfl
  · exact hc.2.1
  exact ((hc.2.2.1 j).ne' h0).elim

theorem common_sufficient (hc : Collection d h l u) (ht : ∀ j, 0 ≤ t j)
    (hp : 0 < p) (hp' : p ≤ 1) (hh : β ≤ p*h) (he : Tests d l u t p β) :
    Joint d h l u t β := by
  refine ⟨ht,support_safe (joint_catalog hc ht) ⟨hp,hp',?_⟩⟩
  rintro ((_ | _) | ⟨j,(_ | _)⟩)
  · simpa [allDegrees,allMult,dual_const] using hh.trans (mul_le_of_le_one_right hp.le hc.2.1)
  · simpa [allDegrees,allMult,dual_const] using hh
  · exact (he j).1
  exact (he j).2

theorem common_necessary [Fintype J] (hc : Collection d h l u)
    (hr : Joint d h l u t β) : ∃ p, 0 < p ∧ p ≤ 1 ∧ β ≤ p*h ∧ Tests d l u t p β := by
  obtain ⟨p,hp,hp',he⟩ := (safe_iff (joint_catalog hc hr.1)).mp hr.2
  refine ⟨p,hp,hp',?_,fun j => ⟨he (.inr (j,false)),he (.inr (j,true))⟩⟩
  simpa [allDegrees,allMult,dual_const] using he (.inl true)

theorem independent_gains [Fintype J] (hc : Collection d h l u)
    (he : ∀ j, Cross (d j) (l j) (u j) (c j)) :
    (∃ t, Joint d h l u t β) ↔ β ≤ h ∧ ∀ j, β ≤ dual (d j) (1+l j*c j) := by
  constructor
  · rintro ⟨t,hr⟩
    obtain ⟨p,hp,hp',hh,ht⟩ := common_necessary hc hr
    refine ⟨hh.trans (mul_le_of_le_one_left hc.1.le hp'),fun j => ?_⟩
    have hb := member_band hc j
    have hd := hc.2.2.1 j
    have h := (robust_iff hd hb (hr.1 j)).mpr ⟨p,hp,hp',hh,ht j⟩
    exact ((minimax hd hb (he j)).2 ⟨t j,h⟩).trans (min_le_right _ _)
  rintro ⟨hh,hu⟩
  refine ⟨c,common_sufficient hc (fun j => (he j).1.le) one_pos le_rfl (by simpa) ?_⟩
  intro j
  rw [one_mul,one_mul]
  exact ⟨hu j,(hu j).trans_eq (he j).2.2.2⟩

end Wardrop
