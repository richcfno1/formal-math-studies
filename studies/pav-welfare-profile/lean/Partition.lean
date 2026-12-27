import Gap
import Minimal

/-! Equality at the next possible number of represented voters.
The k = s(s+2) incumbents are partitioned into s+2 groups of size s. -/

namespace Approval.Partition
open Finset
noncomputable section

abbrev Place (s : ℕ) := Fin (s+2) × Fin s
abbrev Candidate (s : ℕ) := Place s ⊕ Place s
abbrev Voter (s : ℕ) := Fin (s+2) ⊕ Place s

def left (s : ℕ) : Finset (Candidate s) := univ.map Function.Embedding.inl
def right (s : ℕ) : Finset (Candidate s) := univ.map Function.Embedding.inr

variable {s : ℕ}

def supporters : Candidate s → Finset (Voter s)
  | .inl x => {.inl x.1, .inr x}
  | .inr _ => univ.map Function.Embedding.inl

def poll (v : Voter s) : Finset (Candidate s) := univ.filter fun x => v ∈ supporters x

def rate : Voter s → ℝ
  | .inl _ => harm s
  | .inr _ => 1

theorem mem_poll {x : Candidate s} {v : Voter s} : x ∈ poll v ↔ v ∈ supporters x := by
  rw [poll, mem_filter]
  simp

theorem columns (x : Candidate s) : fans poll x = supporters x := by
  ext v
  simp [fans,poll]

theorem shape (s : ℕ) : Shape (left s) (right s) 0 (s*(s+2)) := by
  have he : left s ∩ right s = ∅ := by
    ext x
    cases x <;> simp [left,right]
  simp [Shape, left, right, Place, mul_comm] at he ⊢
  exact he

theorem row_group (i : Fin (s+2)) :
    count (left s) (poll (.inl i)) = s := by
  let f : Fin s ↪ Candidate s :=
    ⟨fun j => .inl (i,j), fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩
  have hf (a) : f a = Sum.inl (i,a) := rfl
  have he : left s ∩ poll (.inl i) = univ.map f := by
    ext x
    rcases x with x | x
    · rcases x with ⟨x,y⟩
      simp [mem_poll,left,supporters,hf]
    simp [mem_poll,left,supporters,hf]
  rw [count, he, card_map, card_univ,Fintype.card_fin]

theorem row_private (x : Place s) : count (left s) (poll (.inr x)) = 1 := by
  have he : left s ∩ poll (.inr x) = {Sum.inl x} := by
    ext y
    cases y <;> simp [mem_poll,left,supporters,eq_comm]
  rw [count,he,card_singleton]

theorem uniform (x : Candidate s) :
    ∑ v ∈ fans poll x, rate v = 1 + harm s := by
  rw [columns]
  cases x with
  | inl x => simp [supporters,rate,add_comm]
  | inr x =>
    rw [supporters,sum_map]
    simp [rate,harm]
    field_simp
    ring

theorem total (T : Finset (Candidate s)) :
    ∑ v, rate v * count T (poll v) = T.card * (1 + harm s) := by
  have h : (T.card : ℝ) * (1 + harm s) = ∑ i ∈ T, ∑ v ∈ fans poll i, rate v := by
    rw [sum_congr rfl (fun _ _ => uniform _), sum_const, nsmul_eq_mul]
  rw [h]
  simp only [fans, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm, count]

theorem winning (s : ℕ) : Winner harm poll (left s) := by
  intro T ht
  have h (v : Voter s) : points harm (count T (poll v)) - rate v * count T (poll v) ≤
      points harm (count (left s) (poll v)) - rate v * count (left s) (poll v) := by
    apply support_line harm_regular
    · cases v
      · rw [row_group,rate]
      exact harm_regular.le_one _
    cases v
    · rw [row_group,rate]
      exact harm_regular.2.2 (Nat.sub_le _ _)
    rw [row_private, rate]
    norm_num [harm]
  have he := sum_le_sum (s := univ) (fun v _ => h v)
  rw [sum_sub_distrib,sum_sub_distrib,total,total,ht] at he
  unfold score
  linarith only [he]

theorem voter_count (hs : 0 < s) :
    represented poll (left s) = (s+2)*(s+1) := by
  have h (v : Voter s) : 0 < count (left s) (poll v) := by
    cases v
    · rw [row_group]
      exact hs
    rw [row_private]
    decide
  simp [represented, h, Voter, Place]
  ring

theorem totals (s : ℕ) :
    welfare poll (left s) = 2 * (s * (s+2) : ℝ) ∧
    welfare poll (right s) = (s+2 : ℝ) * (s * (s+2) : ℝ) := by
  rw [welfare_columns,welfare_columns,left,right,sum_map,sum_map]
  simp [columns,supporters,Place]
  constructor <;> ring

theorem optimum (s : ℕ) : Efficient poll (right s) := by
  intro T ht
  rw [welfare_columns,(totals s).2]
  calc
    _ ≤ ∑ _ ∈ T, (s+2 : ℝ) := by
      apply sum_le_sum
      intro i _
      cases i <;> simp [columns,supporters]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, ht, (shape s).2.1]
      push_cast
      ring

theorem attained (hs : 0 < s) :
    let k := s * (s+2)
    k < cutoff 0 s ∧
    Winner harm poll (left s) ∧ Efficient poll (right s) ∧
    Extremal poll (left s) (right s) 0 k ∧
    k + 1 < represented poll (left s) ∧
    (k+1)*(s+2) = represented poll (left s) * (s+1) := by
  dsimp only
  have hk : 0 < s*(s+2) := by positivity
  have hc := (unrestricted_contact hk (s := s) (by nlinarith)).mpr ⟨by nlinarith,by nlinarith⟩
  obtain ⟨hl,hr⟩ := totals s
  refine ⟨?_, winning s, optimum s, ⟨shape s, hk, by nlinarith,
    (winning s).stable, by rw [hr]; positivity, ?_⟩, ?_, ?_⟩
  · simp [cutoff]
    nlinarith
  · rw [hl,hr,← hc,harmonic_piece hk]
    simp [top,base]
    field_simp
    ring
  · rw [voter_count hs]
    nlinarith
  rw [voter_count hs]
  ring

end
end Approval.Partition
