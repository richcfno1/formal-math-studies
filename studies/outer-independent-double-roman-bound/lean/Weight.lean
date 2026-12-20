import Labels

namespace Roman.Plan

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable (P : Plan G) (i : Fin 2) (x : V)

noncomputable def units (i : Fin 2) (x : V) :=
  if P.k x=0 then 0 else if P.chosen i x then (P.k x-1)*2 else if P.k x=1 then 2 else 3

theorem groupSum : ∑ y ∈ P.group x, P.label i y=P.units i x := by
  by_cases h : G.degree x=1
  · simp [P.empty h,units,Parts.k]
  have a := P.fixed h
  have b : P.k x ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr ⟨x,a⟩)
  have g : ∑ y ∈ (P.group x).erase x, P.label i y =
      (P.k x-1)*(if P.chosen i x then 2 else 0) := by
    rw [← show ((P.group x).erase x).card=P.k x-1 from Finset.card_erase_of_mem a]
    apply Finset.sum_const_nat
    intro y m
    have d := P.rests m
    have c := P.member.mp (Finset.mem_erase.mp m).2
    simp [label,d,c]
  rw [← Finset.sum_erase_add _ _ a,g]
  by_cases z : P.chosen i x <;> simp [units,label,h,b,z]

theorem weight : ∑ x, P.units i x=∑ x, P.label i x := by
  simp_rw [← P.groupSum]
  exact P.partition _

theorem localBound : 2*(P.units 0 x + P.units 1 x)+(P.price x-1) ≤
    5*P.k x+2*(if x ∈ P.removed then P.price x else 0) := by
  unfold units Parts.price chosen
  by_cases r : x ∈ P.removed
  · simp [r]
    split_ifs <;> omega
  have : P.color x = 0 ∨ P.color x = 1 := by omega
  rcases this with e|e <;> simp [r,e] <;> split_ifs <;> omega

theorem sumBound :
    4*gamma G+∑ x, (P.price x-1) ≤ 5*Fintype.card V+2*∑ x ∈ P.removed, P.price x := by
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => P.localBound x)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_mem,
    Finset.univ_inter,P.weight,P.total] at a
  linarith [upper (P.valid 0),upper (P.valid 1)]

end Roman.Plan
