import Smoothing
import Alternating

/-! At a multiple of k+1, the alternating construction is extremal
among all blow-ups of the same cycle into nonempty independent parts. -/
namespace OddPaths
open Finset
noncomputable section
variable {k r t : ℕ}

def first (e : k+1 = 2*r) (i : Fin r) : Slot k := ⟨2*i.val,by omega⟩

theorem first_next (e : k+1=2*r) (i : Fin r) : (first e i + 1).val = 2*i.val+1 := by
  have l : first e i < Fin.last k := by
    rw [Fin.lt_def,Fin.val_last]
    change 2*i.val < k; omega
  exact Fin.val_add_one_of_lt l

def which (e : k+1 = 2*r) (b : Fin r × Bool) :=
  if b.2 then first e b.1 else first e b.1 + 1

theorem which_bij (e : k+1 = 2*r) : Function.Bijective (which e) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Slot,e,mul_comm]⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ z
  have m := congrArg Fin.val z
  have d (v : Fin r) : (first e v).val = 2*v.val := rfl
  cases a <;> cases b <;> simp [which,first_next,d] at m ⊢ <;> omega

theorem sum_pair (e : k+1 = 2*r) (u : Slot k → Slot k) (b : Function.Bijective u)
    (s : Sizes k) :
    ∑ i, s i = ∑ i, (s (u (first e i)) + s (u (first e i+1))) := by
  have h := Fintype.sum_equiv (Equiv.ofBijective _ (b.comp (which_bij e)))
    (s ∘ u ∘ which e) s (fun _ => rfl)
  rw [← h,Fintype.sum_prod_type]
  simp [which]

theorem prod_pair (e : k+1 = 2*r) (u : Slot k → Slot k) (b : Function.Bijective u)
    (s : Sizes k) :
    ∏ i, s i = ∏ i, (s (u (first e i)) * s (u (first e i+1))) := by
  have h := Fintype.prod_equiv (Equiv.ofBijective _ (b.comp (which_bij e)))
    (s ∘ u ∘ which e) s (fun _ => rfl)
  rw [← h,Fintype.prod_prod_type]
  simp [which]

def pairVec (e : k+1 = 2*r) (s : Sizes k) (u : Slot k → Slot k) : Smooth.Vec r :=
  fun i => s (u (first e i)) * s (u (first e i+1))

theorem pair_identity (s : Sizes k) (p : ∀ i, 0 < s i) (z : Smooth.Vec r)
    (same : (∏ i, s i) = ∏ j, z j)
    (a b : Slot k) (i : Fin r) (e : z i = s a * s b) :
    (∏ j ∈ univ.erase a, s j) + (∏ j ∈ univ.erase b, s j) = (s a+s b)*(∏ j ∈ univ.erase i, z j) := by
  let d := ∏ j ∈ univ.erase i, z j
  have total : (∏ j, s j) = d*(s a*s b) :=
    same.trans ((prod_erase_mul _ _ (mem_univ i)).symm.trans (by rw [e]))
  have ja : (∏ j ∈ univ.erase a, s j) = d*s b := by
    apply Nat.eq_of_mul_eq_mul_right (p a)
    rw [prod_erase_mul _ _ (mem_univ a),total]; ring
  have jb : (∏ j ∈ univ.erase b, s j) = d*s a := by
    apply Nat.eq_of_mul_eq_mul_right (p b)
    rw [prod_erase_mul _ _ (mem_univ b),total]; ring
  rw [ja,jb,← mul_add,add_comm (s b),mul_comm]
  
theorem replace_pair (s : Sizes k) (p : ∀ i, 0 < s i) (z : Smooth.Vec r)
    (same : (∏ i, s i) = ∏ j, z j)
    (a b : Slot k) (i : Fin r) (e : z i = s a * s b) :
    (∏ j ∈ univ.erase a, s j) + (∏ j ∈ univ.erase b, s j) ≤ Smooth.term z i := by
  rw [pair_identity s p z same a b i e,Smooth.term,e]
  exact Nat.mul_le_mul_right _ (by nlinarith [p a,p b])
  
theorem pairing_bound (h : 4 ≤ k) (e : k+1=2*r) (s : Sizes k) (p : ∀ i, 0 < s i)
    (u : Slot k → Slot k) (b : Function.Bijective u)
    (budget : ∑ i, pairVec e s u i ≤ r*t) :
    (cycle s h).copies k ≤ r*(t+1)*t^(r-1) := by
  let z := pairVec e s u
  have q (i : Fin r) : 0 < z i := Nat.mul_pos (p _) (p _)
  apply le_trans _ (Smooth.maximum z q budget)
  rw [exact_count,sum_pair e u b]
  apply sum_le_sum
  intro i _
  exact replace_pair s p z (prod_pair e u b s) _ _ i rfl

theorem optimal (h : 4 ≤ k) (e : k+1=2*r) (s : Sizes k) (p : ∀ i, 0 < s i)
    (budget : (cycle s h).size ≤ (k+1)*t) :
    (cycle s h).copies k ≤ r*(t+1)*t^(r-1) := by
  let v : Slot k → Slot k := fun i => i+1
  have b : Function.Bijective v := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ z => add_right_cancel z,rfl⟩
  have sum : (cycle s h).size =
      (∑ i, pairVec e s id i) + (∑ i, pairVec e s v i) := by
    rw [cycle_size,sum_pair e id Function.bijective_id,sum_add_distrib]
    rfl
  rw [sum,e,mul_assoc] at budget
  by_cases f : (∑ i, pairVec e s id i) ≤ r*t
  · exact pairing_bound h e s p id Function.bijective_id f
  · exact pairing_bound h e s p v b (by omega)

theorem alternating_best (h : 4 ≤ k) (e : k+1=2*r) (s : Sizes k) (p : ∀ i, 0 < s i)
    (tp : 0 < t) (budget : (cycle s h).size ≤ (cycle (parts k t) h).size) :
    (cycle s h).copies k ≤ (cycle (parts k t) h).copies k := by
  rw [construction_size h e] at budget
  rw [construction_count h e tp]
  exact optimal h e s p budget

end
end OddPaths
