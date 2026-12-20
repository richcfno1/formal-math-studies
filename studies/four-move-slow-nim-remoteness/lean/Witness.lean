import Sweep
import Certificate

namespace Slow

variable {x y : List Nat} {k m n d : Nat}

theorem difference {bs : List Nat} (h : Below x (caps bs)) :
    (iteration bs 19 ^^^ iteration bs 17).testBit (address bs x) ↔ remoteness 4 x = 18 := by
  have a : (iteration bs 19).testBit (address bs x) ↔ evenSeen 4 (9+1) x :=
    (iteration_spec h).trans (and_iff_right (by decide : 0<9+1)).symm
  have b : (iteration bs 17).testBit (address bs x) ↔ evenSeen 4 9 x :=
    (iteration_spec h).trans (and_iff_right (by decide : 0<9)).symm
  rw [show 18=2*9 by rfl,even_rank,Nat.testBit_xor]
  have t : evenSeen 4 9 x → evenSeen 4 (9+1) x := expanding
  cases aa : (iteration bs 19).testBit (address bs x) <;>
    cases bb : (iteration bs 17).testBit (address bs x) <;>
      rw [aa] at a <;> rw [bb] at b <;> simp_all

theorem isolation {bs : List Nat}
    (e : check bs)
    (h : Below x (caps bs)) :
    remoteness 4 x = 18 ↔ x = caps bs := by
  unfold check at e
  rw [← difference h,e,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
    decide_eq_true_eq,eq_comm,last_iff h]

theorem Step.snoc (a : Nat) (h : Step k x y) : Step k (x++[a]) (y++[a]) := by
  induction h with
  | nil => exact .skip _ .nil
  | skip _ _ ih => exact .skip _ ih
  | take _ _ ih => exact .take _ ih

theorem Step.snoc_take (a : Nat) (h : Step k x y) :
    Step (k+1) (x++[a+1]) (y++[a]) := by
  induction h with
  | nil => exact .take _ .nil
  | skip _ _ ih => exact .skip _ ih
  | take _ _ ih => exact .take _ ih

theorem Step.reverse (h : Step k x y) : Step k x.reverse y.reverse := by
  induction h with
  | nil => exact .nil
  | skip a _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.snoc a
  | take a _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.snoc_take a

theorem reverse_layer (x : List Nat) : layer k d x.reverse ↔ layer k d x := by
  induction d generalizing x with
  | zero => simp [layer]
  | succ d ih =>
    rw [layer,layer]
    constructor
    · rintro f y ⟨t,q⟩ u
      exact f _ ⟨t,q.reverse⟩ ((ih _).mpr u)
    · rintro f y ⟨t,q⟩ u
      have i := q.reverse
      rw [List.reverse_reverse] at i
      exact f _ ⟨t,i⟩ ((ih _).mpr u)

theorem reverse_rank (x : List Nat) : remoteness k x.reverse = remoteness k x := by
  generalize e : remoteness k x = m
  rcases Nat.mod_two_eq_zero_or_one m with p|p
  · rw [show m=2*(m/2) by omega,even_rank] at e ⊢
    simpa only [evenSeen,reverse_layer] using e
  · rw [show m=2*(m/2)+1 by omega,odd_rank] at e ⊢
    simpa only [oddFree,reverse_layer] using e

def witness := [1,1,1,1,5,6,8,9,10,17,17]

theorem unique_below (h : Below x witness) : remoteness 4 x = 18 ↔ x = witness := by
  have r : Below x.reverse (caps box) := by
    rw [show caps box = witness.reverse by rfl]
    exact List.forall₂_reverse_iff.mpr h
  rw [← reverse_rank x,isolation (bs:=box) bitmap r,show caps box=witness.reverse by rfl,List.reverse_inj]

theorem example_critical : Critical 4 18 witness :=
  ⟨(unique_below (below_self witness)).mpr rfl,fun _ u => (unique_below u).mp⟩

theorem refute : ¬Claim := by
  intro h
  have e := (h 11 4 18 (by decide) (by decide) witness rfl example_critical).2.1
  exact (Nat.lt_irrefl 76) e

end Slow
