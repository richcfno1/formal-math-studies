import UTOptimum

/-! # Total leaf count and a universal factorial upper bound -/

namespace TreeD
open Finset
variable {n : ℕ} {T : Schedule}

def leafSlots (T : Schedule) := (T.map (fun p => 2 - need p)).sum

theorem total_births (hs : ∀ p ∈ T, p.1+p.2 ≤ n) :
    ∑ z ∈ range (n+1), births T z = T.length := by
  induction T with
  | nil => simp [births]
  | cons p T ih =>
    obtain ⟨hp,hs'⟩ := List.forall_mem_cons.mp hs
    simp only [show births (p::T) = (fun z => make p z + births T z) from rfl, sum_add_distrib]
    rw [ih hs',List.length_cons,add_comm]
    simp [make,hp]

theorem total_spent (hs : ∀ p ∈ T, p.1+p.2 ≤ n) :
    (∑ z ∈ range (n+1), demand T z) + leafSlots T = 2*T.length := by
  induction T with
  | nil => simp [demand,leafSlots]
  | cons p T ih =>
    obtain ⟨hp,hs'⟩ := List.forall_mem_cons.mp hs
    have he : ∑ z ∈ range (n+1), spend p z = need p := by
      unfold spend need
      rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_range.mpr (by omega)),
        ite_eq_left (mem_range.mpr (by omega))]
    have hn : need p ≤ 2 := by unfold need takeA takeB;split_ifs <;> omega
    rw [show demand (p::T) = (fun z => spend p z + demand T z) from rfl,sum_add_distrib,he,
      List.length_cons,show leafSlots (p::T) = 2 - need p + leafSlots T from rfl]
    have := ih hs'
    omega

theorem leaf_count (h : Complete n T) (hn : 1 < n) : leafSlots T = n := by
  obtain ⟨hl,hg,hf,hs⟩ := h
  have hb := balance hg
  rw [hf] at hb
  have he : (∑ z ∈ range (n+1), births T z) =
      ∑ z ∈ range (n+1), (demand T z + stack n 1 z) :=
    sum_congr rfl fun z _ => by simpa [blank] using hb z
  rw [total_births hs,sum_add_distrib] at he
  have h1 : (∑ z ∈ range (n+1), stack n 1 z) = 1 := by simp [stack,hn]
  have h2 := total_spent hs
  omega

theorem one_root (h : Complete n T) (hn : 1 < n) : births T n = 1 := by
  obtain ⟨_,hg,hf,hs⟩ := h
  have hh : demand T n = 0 := by
    have ho := ordered_all hg
    suffices T.map (fun p => spend p n) = List.replicate T.length 0 by simp [demand,this]
    rw [List.map_eq_replicate_iff]
    intro p hp
    obtain ⟨ha,hb⟩ := ho _ hp
    have hc := hs _ hp
    simp only [spend,ite_eq_right (show n ≠ p.1 by omega),
      ite_eq_right (show n ≠ p.2 by omega),add_zero]
  have hb := balance hg n
  simpa [hf,hh,stack,hn,blank] using hb

theorem fac_merge (m n : ℕ) : m.factorial * n.factorial ≤ (m+n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
  rw [Nat.add_sub_cancel_left,mul_assoc] at h
  exact (Nat.le_mul_of_pos_left _ (Nat.choose_pos (Nat.le_add_right m n))).trans h.le

theorem fac_bound (s : Stock) (n : ℕ) :
    (∏ z ∈ range n, (s z).factorial) ≤ (∑ z ∈ range n, s z).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,sum_range_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (fac_merge _ _)

theorem upper (x : Ranked n) (hn : 1 < n) : ambiguity x ≤ (n-2).factorial := by
  have h := x.complete
  have h1 := (full_capacity h).1
  have h2 := total_births h.2.2.2
  have h3 := h.1
  rw [pot,prod_range_succ,one_root h hn,Nat.factorial_one,mul_one] at h1
  rw [sum_range_succ,one_root h hn] at h2
  rw [formula]
  exact (Nat.le_mul_of_pos_right _ (ties_pos _)).trans (h1.trans
    ((fac_bound _ _).trans (Nat.factorial_le (by omega))))

end TreeD
