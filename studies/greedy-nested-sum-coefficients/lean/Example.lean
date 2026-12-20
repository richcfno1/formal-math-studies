import Criterion
open Finset
namespace Fried

def E (u : Fin 2) : Vec := ⟨range 19,
  fun i => if i=0 then 4+u.val else if i=1 then 4-u.val else if i<4 then 3 else if i<9 then 2 else if i<19 then 1 else 0,
  by intro i; rw [mem_range]; split_ifs <;> omega⟩

def trial (n : ℕ) (a : Vec) (i j : ℕ) :=
  ∏ k ∈ range n, (pre a (k+1) + (if j≤k then 1 else 0) - (if i≤k then 1 else 0) - k)

theorem trial_eq {a : Vec} {i : ℕ} (hp : a i ≠ 0) (n j : ℕ) :
    trial n a i j = mass n (shift a i j) := by
  apply prod_congr rfl
  intro k _
  have := pre_shift (j:=j) hp (k+1)
  unfold slot
  split_ifs at * <;> omega

theorem E_good (u : Fin 2) : feasible 34 0 (E u) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    change (if i=0 then 4+u.val else if i=1 then 4-u.val else if i<4 then 3 else if i<9 then 2 else if i<19 then 1 else 0) = 0
    split_ifs <;> omega
  · exact (by decide +kernel : ∀ v : Fin 2, pre (E v) 35=34) u
  · intro j hj
    exact (by decide +kernel : ∀ v : Fin 2, ∀ i : Fin 34, 0 < slot (E v) i.val) u ⟨j,hj⟩

set_option maxHeartbeats 2000000 in
theorem certified : ∀ u : Fin 2, ∀ i j : Fin 35,
    trial 34 (E u) i.val j.val * E u i.val ≤ mass 34 (E u) * (E u j.val + 1) := by
  decide +kernel

theorem E_best (u : Fin 2) : best 34 0 (E u) := by
  rw [local_global (E_good u)]
  intro i j hi hj hij hp
  rw [comparison (E_good u).1 hi hj hij hp,← trial_eq hp]
  exact certified u ⟨i,by omega⟩ ⟨j,by omega⟩

theorem extra_tie :
    E 0 ≠ E 1 ∧ ∀ b : Vec, (P 34).coeff b ≤ (P 34).coeff (E 0) ∧
      (P 34).coeff b ≤ (P 34).coeff (E 1) := by
  refine ⟨?_,fun b => ?_⟩
  · intro h
    have h' := congrArg (fun a : Vec => a 0) h
    exact (by decide +kernel : E 0 0 ≠ E 1 0) h'
  rw [← actual,← actual,← actual]
  exact ⟨E_best 0 b,E_best 1 b⟩

def A15 : Vec := ⟨range 9,
  fun i => if i<2 then 3 else if i<4 then 2 else if i<9 then 1 else 0,
  by intro i; rw [mem_range]; split_ifs <;> omega⟩

theorem example_input : feasible 15 0 A15 := by
  refine ⟨⟨?_,by decide +kernel⟩,?_⟩
  · intro i hi
    change (if i<2 then 3 else if i<4 then 2 else if i<9 then 1 else 0) = 0
    split_ifs <;> omega
  · intro j hj
    exact (by decide +kernel : ∀ i : Fin 15, 0 < slot A15 i.val) ⟨j,hj⟩

theorem example_value (i t : ℕ) (hi : i ≤ 15)
    (ht : (∏ j ∈ range 15, (slot A15 j + if i ≤ j then 1 else 0))=
      t*((A15 i+1)*cost 15 A15)) : (P 16).coeff (bump A15 i)=t := by
  have hh := formula _ _ _ (shape_bump example_input.1 hi)
  have hm : mass 15 (bump A15 i) = ∏ j ∈ range 15, (slot A15 j + if i ≤ j then 1 else 0) :=
    prod_congr rfl (by intro j hj;exact slot_bump (example_input.2 j (mem_range.mp hj)) i)
  rw [← actual,advance]
  apply Nat.eq_of_mul_eq_mul_right (cost_pos 15 (bump A15 i))
  rw [hh,hm,ht,cost_bump A15 hi]
  simp

theorem correction :
    (P 16).coeff (bump A15 9)=370594350 ∧
    (P 16).coeff (bump A15 4)=361267200 ∧
    (P 16).coeff (bump A15 2)=321126400 ∧
    (P 16).coeff (bump A15 0)=385351680 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply example_value <;> decide +kernel

end Fried
