import Cuts

namespace Tangrams
open List
variable {q : ℕ}

def parity (w : List (Fin q)) (i : ℕ) (a : Fin q) : Fin 2 :=
  ⟨(w.take i).count a % 2, by omega⟩

theorem repeat_parity (w : List (Fin q)) :
    ∃ i j : ℕ, i < j ∧ j ≤ 2^q ∧ parity w i = parity w j := by
  let f : Fin (2^q+1) → (Fin q → Fin 2) := fun i => parity w i.val
  have h : Fintype.card (Fin q → Fin 2) < Fintype.card (Fin (2^q+1)) := by
    rw [Fintype.card_fun]
    simp
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f h
  rcases lt_or_gt_of_ne hij with g | g
  · exact ⟨i.val,j.val,g,by omega,e⟩
  · exact ⟨j.val,i.val,g,by omega,e.symm⟩

theorem even_factor (w : List (Fin q)) (h : 2^q ≤ w.length) :
    ∃ x u y, w = x ++ u ++ y ∧ u ≠ [] ∧ u.length ≤ 2^q ∧ EvenCounts u := by
  obtain ⟨i,j,ij,b,e⟩ := repeat_parity w
  let u := (w.take j).drop i
  have L : u.length = j-i := by simp [u, min_eq_left (show j ≤ w.length by omega)]
  have eq : w.take i ++ u = w.take j := by
    have g := take_append_drop i (w.take j)
    rw [take_take,min_eq_left ij.le] at g
    exact g
  refine ⟨w.take i,u,w.drop j,?_,?_,by omega,?_⟩
  · rw [eq,take_append_drop]
  · intro g
    rw [g,length_nil] at L
    omega
  intro a
  have t : (w.take i).count a % 2 = (w.take j).count a % 2 :=
    congrArg Fin.val (congrFun e a)
  rw [←eq,count_append] at t
  omega

end Tangrams
