import Complement
import Mathlib.Tactic.LinearCombination

namespace Lights
namespace Core

abbrev I := Fin 12

def nbr : I → Finset I :=
  ![{1,2,3},{0,4,5,6},{0,7},{0,8},{1,9},{1,10},{1,11},{2},{3},{4},{5},{6}]

theorem valid : ∀ i, i ∉ nbr i ∧ ∀ j, i ∈ nbr j ↔ j ∈ nbr i := by decide +kernel

theorem volume : ∑ i, (nbr i).card=22 := by decide +kernel

variable {l : ℕ}

def weight (s : ZMod l) : I → ZMod l :=
  ![-2*s,-s,s,s,s,s,s,3*s,3*s,2*s,2*s,2*s]

theorem identify {x : State I l} {s : ZMod l}
    (h : ∀ i, ∑ j ∈ nbr i,x j=s) : x=weight s := by
  have a0 := h 0
  have a1 := h 1
  have a2 := h 2
  have a3 := h 3
  have a4 := h 4
  have a5 := h 5
  have a6 := h 6
  have a7 := h 7
  have a8 := h 8
  have a9 := h 9
  have a10 := h 10
  have a11 := h 11
  simp [nbr] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  funext i
  fin_cases i <;> simp [weight]
  · linear_combination a1-a9-a10-a11
  · linear_combination a0-a7-a8
  · linear_combination a7
  · linear_combination a8
  · linear_combination a9
  · linear_combination a10
  · linear_combination a11
  · linear_combination a2-a1+a9+a10+a11
  · linear_combination a3-a1+a9+a10+a11
  · linear_combination a4-a0+a7+a8
  · linear_combination a5-a0+a7+a8
  · linear_combination a6-a0+a7+a8

theorem sum_weight (s : ZMod l) : ∑ i, weight s i=14*s := by
  simp [Fin.sum_univ_succ,weight]
  ring

theorem zero : weight (0:ZMod l)=0 := by
  funext i
  fin_cases i <;> simp [weight]

end Core
end Lights
