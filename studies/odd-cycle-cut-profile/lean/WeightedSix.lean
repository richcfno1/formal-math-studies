import WeightedFive

/-! With fractional edge capacities one extra atom always suffices. -/

namespace OddCut

open Finset
noncomputable section

def group6 : Fin 6 → I := ![0,1,2,3,4,3]
def first5 (x : Fin 6) : Prop := x ≠ 5
def weights6 (q z e : ℝ) : Fin 6 → ℝ := ![q,q,z,z-e,z,e]

def edge6 (p : ℝ) (x y : Fin 6) : ℝ :=
  if x = 5 ∨ y = 5 then p * full group6 x y else full group6 x y

variable {d p q z e r : ℝ}

theorem edge6_kernel (hp : 0 ≤ p) (hu : p ≤ 1) : Kernel (edge6 p) := by
  constructor
  · intro x y
    unfold edge6
    rw [full_symm group6 x y]
    exact if_congr or_comm rfl rfl
  · intro x y
    unfold edge6
    split
    · exact mul_nonneg hp (bit_nonneg _)
    · exact bit_nonneg _
  · intro x y
    unfold edge6
    split
    · exact (mul_le_of_le_one_right hp (bit_le _)).trans hu
    · exact bit_le _

theorem edge6_core (p : ℝ) : Core (edge6 p) group6 first5 := by
  intro x y hx hy hn
  unfold first5 at hx hy
  simp [edge6,hx,hy,full,bit_true hn]

theorem six_model (hq : 0 < q) (he : 0 < e) (hc : q ≤ z-e)
    (ht : 2*q+3*z=1) (hp : 0 ≤ p) (hu : p ≤ 1) (hd : 2*z*p ≤ q+z-e) :
    RingModel (weights6 q z e) (edge6 p) group6 (2*z*p) := by
  refine ⟨⟨?_,?_⟩,edge6_kernel hp hu,?_,?_,?_⟩
  · intro x
    fin_cases x <;> norm_num [weights6] <;> linarith
  · rw [Fin.sum_univ_six]
    norm_num [weights6]
    linarith
  · intro x
    have h0 := mul_nonneg he.le hp
    rw [avg,Fin.sum_univ_six]
    fin_cases x <;> norm_num [weights6, edge6, group6, full, bit, Near, nx, pv] <;> linarith
  · intro i
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  · intro x y hxy
    by_contra h
    simp [edge6,full, bit_false h] at hxy

theorem six_fixed (hq : 0 < q) (he : 0 < e) (hc : q ≤ z-e)
    (ht : 2*q+3*z=1) (hp : 0 ≤ p) (hu : p ≤ 1) (hd : 2*z*p ≤ q+z-e) :
    Fixed (weights6 q z e) (edge6 p) (2*z*p) (q^2) := by
  have h := six_model hq he hc ht hp hu hd
  have hm (i : I) : q ≤ mass (weights6 q z e) (part group6 first5 i) := by
    unfold mass avg
    rw [Fin.sum_univ_six]
    fin_cases i <;> norm_num [part,group6,first5,bit,weights6] <;> linarith
  have hl := core_bound h (edge6_core p) hq.le hm
  refine ⟨dense_of_model h ((sq_pos_of_pos hq).trans_le hl),le_antisymm ?_ hl,5,?_⟩
  · have hh := join_cap h 0
    unfold size mass avg at hh
    simp only [Fin.sum_univ_six] at hh
    norm_num [weights6,cell,bit,group6,nx] at hh
    simpa [sq,weights6] using hh
  · rw [avg,Fin.sum_univ_six]
    norm_num [weights6, edge6, group6, full, bit, Near, nx, pv]
    ring

theorem weighted_six (hd : 0 < d) (hl : low d < q) (hq : 0 < q) (hu : 5*q < 1) :
    ∃ (w : Fin 6 → ℝ) (A : Fin 6 → Fin 6 → ℝ), Fixed w A d (q^2) := by
  let z := (1-2*q)/3
  let e := min (z-q) (q+z-d)
  let p := d/(2*z)
  unfold low at hl
  have hz : d < 2*z := by unfold z; linarith
  have he : 0 < e := by unfold e z;exact lt_min (by linarith) (by linarith)
  have hc : q ≤ z-e := by linarith [show e ≤ z-q from min_le_left _ _]
  have hd' : d ≤ q+z-e := by linarith [show e ≤ q+z-d from min_le_right _ _]
  have hp : 0 ≤ p := div_nonneg hd.le (by linarith)
  have hp' : p ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2*z)).mpr (by linarith)
  have hdp : 2*z*p = d := mul_div_cancel₀ _ (by linarith)
  have hh := six_fixed hq he hc (by unfold z;ring) hp hp' (hdp.trans_le hd')
  rw [hdp] at hh
  exact ⟨_,_,hh⟩

end
end OddCut
