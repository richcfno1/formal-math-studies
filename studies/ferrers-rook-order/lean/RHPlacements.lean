import RHCompare
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype

/-! # Nonattacking rook placements via factorial moments -/

namespace Rook
open Finset Equiv
noncomputable section
variable {n : ℕ}

abbrev Placement (S : Finset (Fin n)) := (↥S ↪ Fin n)

def restrictTo (S : Finset (Fin n)) (σ : Assignment n) : Placement S :=
  (Function.Embedding.subtype (· ∈ S)).trans σ.toEmbedding

def ways {S : Finset (Fin n)} (p : Placement S) : ℕ := by
  classical
  exact ∑ σ : Assignment n, if restrictTo S σ = p then 1 else 0

def legal (b : Board n) {S : Finset (Fin n)} (p : Placement S) :=
  ∀ i : S, n ≤ b i + (p i).val

def placements (b : Board n) (S : Finset (Fin n)) : ℕ := by
  classical
  exact ∑ p : Placement S, if legal b p then 1 else 0

def rook (b : Board n) (k : ℕ) :=
  ∑ S ∈ powersetCard k univ, placements b S

theorem ways_equal {S : Finset (Fin n)} (p q : Placement S) : ways p = ways q := by
  classical
  obtain ⟨e,he⟩ := Perm.exists_extending_pair p q p.injective q.injective
  unfold ways
  apply Fintype.sum_equiv (Equiv.mulLeft e)
  intro σ
  have hh : restrictTo S σ = p ↔ restrictTo S (e * σ) = q := by
    constructor
    · intro h
      ext i : 1
      change e (restrictTo S σ i) = q i
      rw [h, he]
    · intro h
      ext i : 1
      apply e.injective
      change restrictTo S (e * σ) i = e (p i)
      rw [h,he]
  change (if restrictTo S σ = p then 1 else 0) =
    if restrictTo S (e * σ) = q then 1 else 0
  simp only [hh]

theorem ways_formula {S : Finset (Fin n)} (p : Placement S) :
    ways p = (n-S.card).factorial := by
  classical
  have hle : S.card ≤ n := by simpa using card_le_univ S
  apply Nat.mul_right_cancel (Nat.descFactorial_pos.mpr hle)
  rw [Nat.factorial_mul_descFactorial hle,mul_comm]
  have h : (∑ q : Placement S, ways q) = n.factorial := by
    unfold ways
    rw [sum_comm]
    simp [Assignment,Fintype.card_perm]
  rw [← h]
  simp only [show ∀ q : Placement S, ways q = ways p from fun q => ways_equal q p,
    sum_const,card_univ,smul_eq_mul, Placement,Fintype.card_embedding_eq,
    Fintype.card_coe,Fintype.card_fin]

open scoped Classical

theorem restrict_sum (b : Board n) (S : Finset (Fin n)) :
    (∑ σ : Assignment n, if legal b (restrictTo S σ) then 1 else 0) =
      (n-S.card).factorial * placements b S := by
  classical
  calc
    _ = ∑ σ : Assignment n, ∑ p : Placement S,
        (if restrictTo S σ = p then 1 else 0) * (if legal b p then 1 else 0) := by
      refine sum_congr rfl fun σ _ => ?_
      simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    _ = _ := by
      rw [sum_comm,placements,mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_mul]
      change ways p * _ = _
      rw [ways_formula]

theorem moment (b : Board n) (k : ℕ) :
    (∑ σ : Assignment n, (hits b σ).choose k) = (n-k).factorial * rook b k := by
  classical
  have he (σ : Assignment n) : (hits b σ).choose k =
      ∑ S ∈ powersetCard k univ, if legal b (restrictTo S σ) then 1 else 0 := by
    let H := univ.filter fun i => n ≤ b i + (σ i).val
    have hc : hits b σ = H.card := by simp [H,hits,cell]
    have heq : ((powersetCard k univ).filter fun S => legal b (restrictTo S σ)) =
        powersetCard k H := by
      ext S
      simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
      have hh : legal b (restrictTo S σ) ↔ S ⊆ H := by
        constructor
        · exact fun h i hi => mem_filter.mpr ⟨mem_univ _,h ⟨i,hi⟩⟩
        exact fun h i => (mem_filter.mp (h i.property)).2
      rw [hh,and_comm]
    rw [hc, ← card_powersetCard, ← heq, card_filter]
  simp only [he]
  rw [sum_comm,rook,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [restrict_sum, (mem_powersetCard.mp hS).2]

theorem moment_real (b : Board n) (k : ℕ) :
    score b (fun h => h.choose k) = ((n-k).factorial:ℝ) * rook b k := by
  simp only [score, ← Nat.cast_sum, moment, Nat.cast_mul]

end
end Rook
