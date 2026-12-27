import Optimum

noncomputable section
namespace Relay
open Finset

open scoped Classical
variable {I : Type} [Fintype I] (U : Finset I)

/-- Two unit-half ports in each group. Exactly groups in U have positive traffic. -/
def twins : Fabric I (I × Bool) where
  group := Prod.fst
  onto i := ⟨(i,false),rfl⟩
  shore := id
  weight _ := 1/2
  pos _ := by norm_num
  rate i := if i ∈ U then 1 else 0
  rate_nonneg _ := by split <;> norm_num

def burst (a b : I × Bool) : ℝ :=
  if a.1 = b.1 ∧ a.2 = false ∧ b.2 = true then (twins U).rate a.1 / 2 else 0

theorem twins_demand : Admissible (twins U) (burst U) := by
  constructor
  · intro a b
    unfold burst
    split
    · exact div_nonneg ((twins U).rate_nonneg _) (by norm_num)
    · exact le_rfl
  constructor
  · rintro ⟨a,i⟩ ⟨b,j⟩ h
    unfold burst at h
    split at h
    next he =>
      refine ⟨he.1,?_⟩
      change a = b ∧ i = false ∧ j = true at he
      simp [twins,he.2.1,he.2.2]
    next => exact (h rfl).elim
  · rintro ⟨i,b⟩
    rw [Fintype.sum_prod_type]
    cases b <;> simp [burst,twins,ite_mul,div_eq_mul_inv]

theorem twins_mass (i : I) : mass (twins U) i = 1 := by
  rw [mass,sites,sum_filter,Fintype.sum_prod_type]
  simp [twins]

theorem twins_room (T : Finset I) :
    room (twins U) T =
    (T.card : ℝ)*(2*Fintype.card I - (T.card : ℝ) - 1)/2 := by
  simp [room,totalMass,bulk,squares,twins_mass]
  ring

theorem active_need : need (target (twins U)) U = U.card := by
  unfold need target
  simp_rw [twins_mass,one_mul]
  calc
    _ = ∑ _i ∈ U, (1:ℝ) := sum_congr rfl fun i hi => by simp [twins,hi]
    _ = _ := by simp

theorem full_need : need (target (twins U)) univ = U.card := by
  unfold need target
  simp_rw [twins_mass,one_mul]
  simp [twins]

theorem active_prefix (i : I) : initial (twins U) i = if i ∈ U then U else univ := by
  ext j
  rw [mem_initial]
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [twins,hi,hj]

variable [Nontrivial I]

def threshold := 2 / (2*(Fintype.card I : ℝ) - U.card - 1)

theorem prefix_den : 0 < 2*(Fintype.card I : ℝ) - U.card - 1 := by
  have h0 : (1 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.one_lt_card
  have h1 : (U.card : ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ U
  linarith

theorem active_price {i : I} (hi : i ∈ U) :
    price (twins U) i = threshold U := by
  rw [price,active_prefix,ite_eq_left hi,active_need,twins_room,threshold]
  have hn := prefix_den U
  have hc : 0 < (U.card : ℝ) := by exact_mod_cast card_pos.mpr (show U.Nonempty from ⟨i,hi⟩)
  field_simp

theorem full_slack (hm : U.card + 2 ≤ Fintype.card I) :
    need (target (twins U)) univ < threshold U * room (twins U) univ := by
  rw [full_need,twins_room,card_univ,threshold]
  have hp := prefix_den U
  have hh : (U.card : ℝ) + 2 ≤ Fintype.card I := by exact_mod_cast hm
  field_simp
  nlinarith [mul_pos (show 0 < (Fintype.card I : ℝ) - U.card by linarith)
    (show 0 < (Fintype.card I : ℝ) - U.card - 1 by linarith)]


theorem attained (hu : U.Nonempty) (hm : U.card + 2 ≤ Fintype.card I) :
    optimum (twins U) = threshold U := by
  apply le_antisymm
  · apply max'_le
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    by_cases hj : j ∈ U
    · exact (active_price U hj).le
    · apply (div_le_iff₀ (initial_pos (twins U) j)).mpr
      rw [active_prefix,ite_eq_right hj]
      exact (full_slack U hm).le
  · obtain ⟨i,hi⟩ := hu
    rw [← active_price U hi]
    exact le_max' _ _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem unique_tight (hu : U.Nonempty) (hm : U.card + 2 ≤ Fintype.card I)
    {T : Finset I} (ht : T.Nonempty) :
    need (target (twins U)) T = threshold U * room (twins U) T ↔ T = U := by
  have hp : 0 < threshold U := div_pos (by norm_num) (prefix_den U)
  constructor
  · intro he
    have mx (W : Finset I) : excess (twins U) (threshold U) W ≤
        excess (twins U) (threshold U) T := by
      have hr := (optimum_iff (twins_demand U) hp.le).mpr (attained U hu hm).le
      have h := (exact_cuts _ (twins_demand U)).mp hr W
      rw [double] at h
      unfold excess
      rw [he,sub_self]
      exact sub_nonpos.mpr h
    obtain ⟨k,hk⟩ := ordering (twins U) hp mx ht
    rw [active_prefix] at hk
    split at hk
    · exact hk
    · rw [hk] at he
      exact ((full_slack U hm).ne he).elim
  · intro h
    obtain ⟨i,hi⟩ := hu
    have e := (div_eq_iff (initial_pos (twins U) i).ne').mp (active_price U hi)
    rw [active_prefix,ite_eq_left hi] at e
    exact h.symm ▸ e

end Relay
