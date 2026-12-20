import Circular.GridClock
import Circular.GridAligned
import Circular.GridOff
import Circular.GridUpper

/-!
# Finite source words for the batch construction

Take a prefix of the auxiliary grid word on 2A+1 letters, and
distinguish the two halves by a tag. A match of length z at a shift
d at most half a turn cannot cross the join, so the linear bound on
the prefix implies 2 A z ≤ d. For a longer shift interchange the arcs.
-/
namespace IGrid

private def tagged {A : Nat} (T : Nat) (v : Nat → Fin (2*A+1))
    (i : Nat) : Fin (4*A+2) :=
  ⟨2*(v (i%T)).val + (if i%T < T/2 then 0 else 1),
    by have := (v (i%T)).isLt; split <;> omega⟩

private theorem tagged_eq {A T d i : Nat} {v : Nat → Fin (2*A+1)}
    (ht : 0 < T) (half : 2*d ≤ T) (eq : tagged T v i = tagged T v (i+d)) :
    i%T + d < T ∧ v (i%T) = v (i%T+d) := by
  have hi := Nat.mod_lt i ht
  have e := congrArg Fin.val eq
  simp only [tagged] at e
  rw [← Nat.mod_add_mod] at e
  by_cases small : i%T+d < T
  · rw [Nat.mod_eq_of_lt small] at e
    refine ⟨small, Fin.ext ?_⟩
    split at e <;> split at e <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : T ≤ i%T+d),
      Nat.mod_eq_of_lt (by omega : i%T+d-T < T)] at e
    split at e <;> split at e <;> omega

theorem tokens (A T : Nat) (ha : 50 ≤ A) (ht : 0 < T) (_even : 2 ∣ T) :
    ∃ w : Nat → Fin (4*A+2), (∀ i, w (i+T) = w i) ∧
      ∀ i d z, 0 < d → d < T →
        (∀ j, j < z → w (i+j) = w (i+d+j)) → 2*A*z ≤ d := by
  obtain ⟨m,hm,v,_,safe⟩ := Grid.upper Grid.clocks Grid.aligned Grid.off (2*A+1) (by omega) T
  let w := tagged T v
  have per (i : Nat) : w (i+T) = w i := by simp [w,tagged]
  have near (i d z : Nat) (hd : 0 < d) (half : 2*d ≤ T)
      (he : ∀ j, j < z → w (i+j) = w (i+d+j)) : 2*A*z ≤ d := by
    have pos (j : Nat) (hj : j < z) :
        i%T+j+d < T ∧ v (i%T+j) = v (i%T+j+d) := by
      have at_j (r : Nat) (hr : r < z) :
          (i+r)%T+d < T ∧ v ((i+r)%T) = v ((i+r)%T+d) :=
        tagged_eq ht half (by rw [show i+r+d = i+d+r by omega];exact he _ hr)
      have h : (i+j)%T = i%T+j := by
        induction j with
        | zero => rfl
        | succ j ih =>
          have a := (at_j j (by omega)).1
          rw [← Nat.add_assoc,← Nat.mod_add_mod,
            Nat.mod_eq_of_lt (by omega : (i+j)%T+1<T),ih (by omega),Nat.add_assoc]
      rw [← h]
      exact at_j _ hj
    by_cases hz : z = 0
    · simp [hz]
    have last := (pos (z-1) (by omega)).1
    have b := safe (i%T) (d+z) d (by omega) hd (by omega) (by
      intro j hj
      rw [show i%T+d+j = i%T+j+d by omega]
      exact (pos j (by omega)).2)
    rw [Nat.add_sub_cancel,Nat.mul_add,Nat.add_mul,Nat.one_mul] at b
    omega
  refine ⟨w,per,?_⟩
  intro i d z hd hdt he
  by_cases half : 2*d ≤ T
  · exact near _ _ _ hd half he
  apply Nat.le_trans (near (i+d) (T-d) z (by omega) (by omega) ?_) (by omega)
  intro j hj
  rw [show i+d+(T-d)+j = i+j+T by omega, per]
  exact (he j hj).symm

end IGrid
