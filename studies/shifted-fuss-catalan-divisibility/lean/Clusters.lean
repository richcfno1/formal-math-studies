import Blocks

noncomputable section
namespace Ballot
open Finset Filter Topology

variable {m q : ℕ}

structure Cluster (q m : ℕ) where
  members : Finset ℕ
  center : ℕ
  has_center : center ∈ members
  sub : members ⊆ primes q m
  size : m^5 ≤ members.card
  near : ∀ p ∈ members, p ≤ center + m^9 ∧ center ≤ p + m^9

theorem coarse_bound (hm : 0 < m) {p : ℕ} (hp : p ∈ primes q m) :
    p < 65536 * m^16 := by
  have h : m+1 ≤ 2*m := by omega
  calc
    _ < (m+1)^16 := ((mem_primes q).mp hp).1.2
    _ ≤ (2*m)^16 := Nat.pow_le_pow_left h _
    _ = _ := by ring

theorem one_cluster (hm : 0 < m) {s : Finset ℕ} (hs : s ⊆ primes q m)
    (hc : 65536 * m^12 < s.card) : ∃ A : Cluster q m, A.members ⊆ s := by
  let f := fun p : ℕ => p / m^9
  let t := range (65536 * m^7)
  have hm9 : 0 < m^9 := by positivity
  have hf : Set.MapsTo f s t := by
    intro p hp
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hm9).mpr
    rw [show 65536 * m^7 * m^9 = 65536 * m^16 by ring]
    exact coarse_bound hm (hs hp)
  obtain ⟨i,hi⟩ : ∃ i : ℕ, m^5 < (s.filter fun p => f p = i).card := by
    by_contra! h
    apply hc.not_ge
    calc
      s.card = _ := card_eq_sum_card_fiberwise hf
      _ ≤ ∑ _ ∈ t, m^5 := sum_le_sum fun i _ => h i
      _ = _ := by unfold t;rw [sum_const,smul_eq_mul,card_range];ring
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hi)
  have hu := filter_subset (fun p => f p = i) s
  refine ⟨⟨_,a,ha,Subset.trans hu hs,hi.le,?_⟩,hu⟩
  intro p hp
  have h₁ : p / m^9 = a / m^9 :=
    ((mem_filter.mp hp).2).trans (mem_filter.mp ha).2.symm
  have hp₁ := Nat.mul_div_le p (m^9)
  have hp₂ := Nat.lt_mul_div_succ p hm9
  have ha₁ := Nat.mul_div_le a (m^9)
  have ha₂ := Nat.lt_mul_div_succ a hm9
  rw [h₁] at hp₁ hp₂
  rw [mul_add,mul_one] at hp₂ ha₂
  omega

theorem two_clusters [NeZero q] (N : ℕ) :
    ∃ m > N, ∃ A B : Cluster q m, A.center + m^12 ≤ B.center ∧
      Disjoint A.members B.members := by
  obtain ⟨m,hm,hs⟩ := large_shell q (max N 65539)
  have h : 0 < m := by omega
  have h1 : 65539 * m^12 < (primes q m).card := by
    refine lt_of_lt_of_le ?_ hs
    rw [pow_succ m 12,mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  obtain ⟨A,_⟩ := one_cluster h (Subset.refl (primes q m)) (by omega)
  let W := Icc (A.center - m^12) (A.center + m^12)
  have hw : W.card ≤ 2*m^12+1 := by unfold W;rw [Nat.card_Icc];omega
  have hcard : 65536*m^12 < (primes q m \ W).card := by
    have he := card_le_card_sdiff_add_card (s:=primes q m) (t:=W)
    have hp : 0 < m^12 := by positivity
    omega
  obtain ⟨B,hB⟩ := one_cluster h sdiff_subset hcard
  have hA : A.members ⊆ W := by
    intro p hp
    have h₁ := A.near p hp
    have h₂ : m^9 ≤ m^12 := Nat.pow_le_pow_right h (by decide)
    apply mem_Icc.mpr;omega
  have hd : Disjoint A.members B.members :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hB hb)).2 (hA ha)
  have he := (mem_sdiff.mp (hB B.has_center)).2
  unfold W at he
  rw [mem_Icc] at he
  refine ⟨m,by omega,?_⟩
  by_cases hh : A.center + m^12 ≤ B.center
  · exact ⟨A,B,hh,hd⟩
  · exact ⟨B,A,by omega,hd.symm⟩

end Ballot
