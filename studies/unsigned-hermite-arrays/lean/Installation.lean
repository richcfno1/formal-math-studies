import Trim

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}

theorem discrete_minimum (r c k l t u : ℕ) (hl : 0 < l)
    (h : k*t ≤ l*u) (lo : 2*c*(k-1) ≤ r*t) (hi : r*t ≤ 2*c*(k+1)) :
    r*t+2*c*k ≤ r*u+2*c*l := by
  have hw := Nat.mul_le_mul_left r h
  apply Nat.le_of_mul_le_mul_left _ hl
  rcases lt_trichotomy k l with ha|ha|ha
  · have hb := hi.trans (Nat.mul_le_mul_left (2*c) ha)
    have hc := Nat.mul_le_mul_left (l-k) hb
    rw [Nat.sub_mul,Nat.sub_mul] at hc
    have he := Nat.mul_le_mul_right (2*c*l) ha.le
    rw [Nat.sub_le_iff_le_add] at hc
    nlinarith only [hc,hw,Nat.sub_add_cancel he]
  · subst l
    nlinarith only [hw]
  have hb := (Nat.mul_le_mul_left (2*c) (show l ≤ k-1 by omega)).trans lo
  have hc := Nat.mul_le_mul_left (k-l) hb
  rw [Nat.sub_mul,Nat.sub_mul] at hc
  have he := Nat.mul_le_mul_right (r*t) ha.le
  rw [Nat.sub_le_iff_le_add] at hc
  nlinarith only [hc,hw,Nat.sub_add_cancel he]

variable (J : ι → Station) (d : ℕ) (S : Finset ι)

def bill (c : ℕ) := spent J S + c*S.card

theorem tariff {k t r c : ℕ} (hd : 0 < d) (hp : active J S) (h : robust J d S (r+1))
    (he : d = k*t) (lo : 2*c*(k-1) ≤ r*t) (hi : r*t ≤ 2*c*(k+1)) :
    2*d+r*t+c*(2*k+r) ≤ bill J S c := by
  obtain ⟨u,l,_,hl,hu,hc,hs⟩ := tradeoff J d S hd hp h
  have h₁ := discrete_minimum r c k l t u hl (he ▸ hu) lo hi
  have h₂ := Nat.mul_le_mul_left c hc
  unfold bill
  nlinarith only [h₁,h₂,hs]

theorem quote (k t r c : ℕ) (hk : 0 < k) (ht : 0 < t) :
    active (regular t) (Finset.range (2*k+r)) ∧
    robust (regular t) (k*t) (Finset.range (2*k+r)) (r+1) ∧
    bill (regular t) (Finset.range (2*k+r)) c = 2*(k*t)+r*t+c*(2*k+r) := by
  refine ⟨fun i _ => by rw [regular_cost]; exact ht,?_,?_⟩
  · simpa only [show 2*k+(r+1)-1 = 2*k+r by omega] using build k t (r+1) hk
  simp [bill,spent,regular_cost,add_mul,mul_assoc]

theorem tariff_optimum (r c k t : ℕ) (hk : 0 < k) (ht : 0 < t)
    (lo : 2*c*(k-1) ≤ r*t) (hi : r*t ≤ 2*c*(k+1)) :
    IsLeast {b | ∃ J' : ℕ → Station, ∃ U, active J' U ∧
      robust J' (k*t) U (r+1) ∧ bill J' U c = b} (2*(k*t)+r*t+c*(2*k+r)) := by
  refine ⟨⟨_,_,quote k t r c hk ht⟩,?_⟩
  rintro _ ⟨F,U,hp,h,rfl⟩
  exact tariff F _ U (Nat.mul_pos hk ht) hp h rfl lo hi

end Herald
