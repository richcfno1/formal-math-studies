import Formula

open Finset
namespace Fried

variable {n m i : ℕ} {a b : Vec}

def suffix (n i : ℕ) (a b : Vec) :=
  a i ≤ b i ∧ ∀ j, i ≤ j → j < n → slot a j ≤ slot b j

/-- Use the last prefix on which the longer vector has not yet
overtaken the shorter one. Remove the next exponent unit. -/
theorem remove (ha : feasible n m a) (hb : feasible n (m+1) b) :
    ∃ i c, i ≤ n ∧ b=bump c i ∧ feasible n m c ∧ suffix n i a c := by
  let s := (range (n+1)).filter (fun j => pre b j ≤ pre a j)
  have hne : s.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [pre]⟩⟩
  obtain ⟨i,hi,hu⟩ := exists_max_image s id hne
  obtain ⟨hin,hpre⟩ := mem_filter.mp hi
  have hil := Nat.le_of_lt_succ (mem_range.mp hin)
  have hg : ∀ j, i < j → j ≤ n+1 → pre a j < pre b j := by
    intro j hj hjn
    by_cases he : j=n+1
    · rw [he,ha.1.2,hb.1.2];omega
    by_contra! hc
    have hh : j ≤ i := hu j (mem_filter.mpr ⟨mem_range.mpr (by omega),hc⟩)
    omega
  have he := hg (i+1) (by omega) (by omega)
  rw [pre_step,pre_step] at he
  have hbi : b i ≠ 0 := by omega
  have hs : ∀ j, i ≤ j → j < n → slot a j ≤ slot (lower b i) j := by
    intro j hij hj
    rw [slot_lower hbi,ite_eq_left hij]
    have := hg (j+1) (by omega) (by omega)
    unfold slot
    omega
  refine ⟨i,lower b i,hil,(restore hbi).symm,⟨shape_lower hb.1 hil hbi,?_⟩,
    (by rw [lowered,ite_eq_left rfl]; omega),hs⟩
  intro j hj
  by_cases h : i ≤ j
  · exact lt_of_lt_of_le (ha.2 j hj) (hs _ h hj)
  rw [slot_lower hbi,ite_eq_right h,Nat.sub_zero]
  exact hb.2 j hj

theorem exchange_mass (ha : feasible n m a) (hb : feasible n m b) (hs : suffix n i a b) :
    mass n (bump b i) * mass n a ≤ mass n b * mass n (bump a i) := by
  unfold mass
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod
  intro j hj
  have hjn := mem_range.mp hj
  rw [slot_bump (hb.2 j hjn),slot_bump (ha.2 j hjn)]
  by_cases h : i ≤ j
  · rw [ite_eq_left h];nlinarith [hs.2 j h hjn]
  rw [ite_eq_right h];simp

theorem exchange (ha : feasible n m a) (hb : feasible n m b)
    (hi : i ≤ n) (hs : suffix n i a b) :
    C n (m+1) (bump b i) * C n m a ≤ C n m b * C n (m+1) (bump a i) := by
  have hmass := exchange_mass ha hb hs
  have htotal :
      (C n (m+1) (bump b i) * cost n (bump b i)) * (C n m a * cost n a) ≤
      (C n m b * cost n b) * (C n (m+1) (bump a i) * cost n (bump a i)) := by
    rw [formula _ _ _ (shape_bump hb.1 hi),formula _ _ _ ha.1,formula _ _ _ hb.1,
      formula _ _ _ (shape_bump ha.1 hi)]
    nlinarith only [Nat.mul_le_mul_left ((m+1).factorial * m.factorial) hmass]
  have hc : cost n b * cost n (bump a i) ≤ cost n (bump b i) * cost n a := by
    rw [cost_bump a hi,cost_bump b hi]
    nlinarith only [Nat.mul_le_mul_right (cost n a * cost n b) hs.1]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (cost_pos n b) (cost_pos n (bump a i)))
  nlinarith only [htotal,Nat.mul_le_mul_left (C n (m+1) (bump b i)* C n m a) hc]

theorem dominate (ha : feasible n m a) (ho : best n m a)
    (hb : feasible n (m+1) b) :
    ∃ i c, i ≤ n ∧ b=bump c i ∧ feasible n m c ∧
      C n (m+1) b * C n m a ≤ C n m c * C n (m+1) (bump a i) ∧
      C n (m+1) b ≤ C n (m+1) (bump a i) := by
  obtain ⟨i,c,hi,rfl,hc,hs⟩ := remove ha hb
  have he := exchange ha hc hi hs
  refine ⟨i,c,hi,rfl,hc,he,?_⟩
  apply Nat.le_of_mul_le_mul_right _ ((positive_iff ..).mpr ha)
  nlinarith only [he,Nat.mul_le_mul_right (C n (m+1) (bump a i)) (ho c)]

theorem greedy (ha : feasible n m a) (ho : best n m a)
    (h : ∀ j, j ≤ n → C n (m+1) (bump a j) ≤ C n (m+1) (bump a i)) :
    best n (m+1) (bump a i) := by
  intro b
  by_cases hb : 0 < C n (m+1) b
  · obtain ⟨j,_,hj,_,_,_,he⟩ := dominate ha ho ((positive_iff ..).mp hb)
    exact he.trans (h j hj)
  omega

theorem backward (ha : feasible n m a) (ho : best n m a)
    (hb : best n (m+1) b) :
    ∃ i c, i ≤ n ∧ b=bump c i ∧ feasible n m c ∧ best n m c ∧
      C n (m+1) b=C n (m+1) (bump a i) := by
  have hp : 0 < C n (m+1) b := lt_of_lt_of_le
    ((positive_iff ..).mpr (feasible_bump ha (le_refl n))) (hb _)
  obtain ⟨j,c,hj,he,hc,hm,hl⟩ := dominate ha ho ((positive_iff ..).mp hp)
  have hh := Nat.le_antisymm hl (hb _)
  refine ⟨j,c,hj,he,hc,?_,hh⟩
  intro d
  apply le_trans (ho d)
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← hh] at hm
  exact hm.trans_eq (Nat.mul_comm ..)

end Fried
