import Optimal

/-! Rigidity at equality in the cyclic optimization. -/
namespace OddPaths
open Finset
noncomputable section
variable {k r t : ℕ}

namespace Smooth
theorem forced (x : Vec r) (pos : ∀ i, 0<x i) (b : (∑ i, x i) ≤ r*t)
    (g : r*(t+1)*t^(r-1) ≤ value x) : ∀ i, x i = t := by
  have h : ∀ i, x i ≤ t := by
    by_contra! z
    obtain ⟨i,hi⟩ := z
    have m : ∃ j, x j<t := by
      by_contra! q
      have f : (∑ _ : Fin r, t) < ∑ i, x i := sum_lt_sum (fun j _ => q j) ⟨i,mem_univ _,hi⟩
      simp at f
      omega
    obtain ⟨j,hj⟩ := m
    obtain ⟨y,p,c,_,v⟩ := move x pos hi hj
    exact (not_lt_of_ge ((maximum y p (c.le.trans b)).trans g)) v
  have total : (∑ i, term x i) = ∑ _ : Fin r, (t+1)*t^(r-1) := by
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← mul_assoc]
    exact le_antisymm (maximum x pos b) g
  intro i
  have w := (sum_eq_sum_iff_of_le (fun j _ => coordinate x h j)).mp total i (mem_univ i)
  by_contra ne
  have a := h i
  have l : term x i < (t+1)*t^(r-1) := by
    calc
      _ < (t+1)*∏ j ∈ univ.erase i, x j := Nat.mul_lt_mul_of_pos_right
        (by omega : x i + 1 < t + 1) (prod_pos fun j _ => pos j)
      _ ≤ (t+1)*∏ _ ∈ univ.erase i, t :=
        Nat.mul_le_mul_left _ (prod_le_prod fun j _ => h j)
      _ = _ := by rw [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  exact l.ne w
end Smooth

theorem forced_pair (h : 4 ≤ k) (e : k+1=2*r) (s : Sizes k) (p : ∀ i, 0 < s i)
    (u : Slot k → Slot k) (b : Function.Bijective u)
    (budget : ∑ i, pairVec e s u i ≤ r*t) (big : r*(t+1)*t^(r-1) ≤ (cycle s h).copies k) :
    (∑ i, pairVec e s u i) = r*t ∧
    ∀ i, pairVec e s u i = t ∧ s (u (first e i)) + s (u (first e i + 1)) = t + 1 := by
  let z := pairVec e s u
  have q (i : Fin r) : 0 < z i := Nat.mul_pos (p _) (p _)
  let f (i : Slot k) := ∏ j ∈ univ.erase i, s j
  let v (i : Fin r) := f (u (first e i)) + f (u (first e i+1))
  have ve : (cycle s h).copies k = ∑ i, v i := (exact_count s h).trans (sum_pair e u b f)
  have vle (i : Fin r) (_ : i ∈ univ) : v i ≤ Smooth.term z i :=
    replace_pair s p z (prod_pair e u b s) _ _ i rfl
  have lb := big.trans (ve.le.trans (sum_le_sum vle))
  have c := Smooth.forced z q budget lb
  constructor
  · change (∑ i, z i) = r*t
    simp [c]
  intro i
  refine ⟨c i,?_⟩
  have j : (∑ i, v i) = ∑ i, Smooth.term z i := le_antisymm (sum_le_sum vle)
    (((Smooth.maximum z q budget).trans big).trans ve.le)
  have a := (sum_eq_sum_iff_of_le vle).mp j i (mem_univ i)
  have y : v i = (s (u (first e i)) + s (u (first e i+1))) * ∏ j ∈ univ.erase i, z j :=
    pair_identity s p z (prod_pair e u b s) _ _ i rfl
  rw [y,Smooth.term,c] at a
  exact Nat.eq_of_mul_eq_mul_right (prod_pos fun j _ => q j) a

theorem alternating_only (h : 4 ≤ k) (e : k+1=2*r) (s : Sizes k) (p : ∀ i, 0 < s i)
    (budget : (cycle s h).size ≤ (k+1)*t)
    (big : r*(t+1)*t^(r-1) ≤ (cycle s h).copies k) (a : Slot k) :
    (s a = 1 ∧ s (a+1) = t) ∨ (s a = t ∧ s (a+1) = 1) := by
  let u : Slot k → Slot k := fun i => i+a
  let v : Slot k → Slot k := fun i => i+(1+a)
  have rot (c : Slot k) : Function.Bijective (fun i : Slot k => i+c) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ z => add_right_cancel z,rfl⟩
  have sum : (cycle s h).size =
      (∑ i, pairVec e s u i) + (∑ i, pairVec e s v i) := by
    rw [cycle_size,sum_pair e u (rot a),sum_add_distrib]
    have step (i : Slot k) : u i+1=u (i+1) := add_right_comm _ _ _
    have next (i : Slot k) : u (i+1)=v i := (add_assoc i 1 a)
    simp only [step,pairVec]
    congr 1
    simp only [next]
  rw [sum,e,mul_assoc] at budget
  have j : (∑ i, pairVec e s u i) ≤ r*t := by
    by_contra! f
    have w := (forced_pair h e s p v (rot _) (show (∑ i, pairVec e s v i) ≤ r*t by omega) big).1
    omega
  let i : Fin r := ⟨0,by omega⟩
  obtain ⟨prod,tot⟩ := (forced_pair h e s p u (rot _) j big).2 i
  have o : first e i = 0 := Fin.ext rfl
  rw [pairVec,o] at prod
  rw [o] at tot
  simp only [u,zero_add,add_comm 1 a] at prod tot
  by_cases w : s a = 1
  · left; omega
  right
  have x : s (a+1) = 1 := by
    by_contra ne
    have y : 2 ≤ s a := by have := p a; omega
    have z : 2 ≤ s (a+1) := by have := p (a+1); omega
    nlinarith
  omega

end
end OddPaths
