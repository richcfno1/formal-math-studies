import Intermediate.IGridClosureSpec

/-!
# Batch permutations

A transition first changes the labels of the indicated groups.
Only a special end also precomposes the resulting permutation with
the seam permutation. We track the number of changes modulo four.
-/
namespace IGrid.Closure

def turn (m : Nat) (mask : Nat → Nat → Bool) (k x : Nat) :=
  if mask k (x/6) then spin m x else x

def flow (m A : Nat) (sp : Nat → Bool) (mask : Nat → Nat → Bool) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => flow m A sp mask k (turn m mask k (if sp k then seamPerm m A x else x))

variable {m A h : Nat} {sp : Nat → Bool} {mask : Nat → Nat → Bool}

theorem turn_group (m k x : Nat) (mask : Nat → Nat → Bool) :
    turn m mask k x / 6 = x/6 := by
  unfold turn
  split
  · exact spin_group m x
  · rfl

theorem turn_inj {k x y : Nat} (eq : turn m mask k x = turn m mask k y) : x=y := by
  have grp := congrArg (fun i => i / 6) eq
  change turn m mask k x / 6 = turn m mask k y / 6 at grp
  rw [turn_group,turn_group] at grp
  unfold turn at eq
  rw [grp] at eq
  split at eq
  · exact spin_inj _ eq
  · exact eq

theorem flow_inj (sh : Grid.Shape m A h) (k x y : Nat)
    (eq : flow m A sp mask k x = flow m A sp mask k y) : x=y := by
  induction k generalizing x y with
  | zero => exact eq
  | succ k ih =>
    rw [flow,flow] at eq
    have e := turn_inj (ih _ _ eq)
    split at e
    · exact seamPerm_inj sh e
    · exact e

theorem flow_bound (sh : Grid.Shape m A h) (k x : Nat) (hx : x ≤ A) :
    flow m A sp mask k x ≤ A := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [flow]
    apply ih
    have e : (if sp k then seamPerm m A x else x) ≤ A := by
      split
      · exact seamPerm_bound _ hx
      · exact hx
    generalize (if sp k then seamPerm m A x else x) = y at e ⊢
    unfold turn
    split
    · exact spin_bound sh e
    · exact e

theorem flow_per {n : Nat} (hp : ∀ i, sp (i+n)=sp i)
    (hm : ∀ i, mask (i+n)=mask i) (init : ∀ x, flow m A sp mask n x=x) (k : Nat) :
    flow m A sp mask (k+n) = flow m A sp mask k := by
  induction k with
  | zero =>
    rw [Nat.zero_add]
    exact funext init
  | succ k ih =>
    funext x
    rw [show k+1+n=k+n+1 by omega,flow,flow,ih,hp,turn,turn,hm]

private def advance (r : Nat) := [0,1,3,5,2,4].getD r 0

private theorem spin_pos {q r : Nat} (hq : q<m) (hr : r<6) :
    spin m (6*q+r)=6*q+advance r := by
  have e : (6*q+r)%6=r := by omega
  have lt : 6*q+r < 6*m := by omega
  rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [spin,lt,e,advance,List.getD] <;> omega

theorem spin3 (m x : Nat) : spin m (spin m (spin m x)) = unspin m x := by
  by_cases ge : 6*m ≤ x
  · simp [spin,unspin,Nat.not_lt.mpr ge]
  have loop : ∀ r : Fin 6,
      advance (advance (advance (advance r.val))) = r.val := by decide
  have valid : ∀ r : Fin 6, advance r.val < 6 := by decide
  have small (r : Nat) (hr : r<6) : advance r < 6 := valid ⟨r,hr⟩
  have hq : x/6 < m := by omega
  have hr : x%6 < 6 := by omega
  have e (r : Nat) (hr : r < 6) (q : Nat) (hq : q < m) :
      spin m (spin m (spin m (spin m (6*q+r)))) = 6*q+r := by
    rw [spin_pos hq hr,spin_pos hq (small _ hr),
      spin_pos hq (small _ (small _ hr)),spin_pos hq (small _ (small _ (small _ hr)))]
    exact congrArg (6*q+·) (loop ⟨r,hr⟩)
  apply spin_inj m
  rw [spin_unspin]
  simpa only [Nat.div_add_mod] using e (x%6) hr (x/6) hq

theorem repeat_spin (m n x : Nat) :
    repeatMap (spin m) n x = repeatMap (spin m) (n%4) x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 4
    · rw [Nat.mod_eq_of_lt small]
    have e := repeatMap_add (spin m) 4 (n-4) x
    have cycle : repeatMap (spin m) 4 x=x := by
      change spin m (spin m (spin m (spin m x)))=x
      rw [spin3 m x,spin_unspin]
    rw [show 4+(n-4)=n by omega,cycle,ih (n-4) (by omega)] at e
    rw [e,show (n-4)%4=n%4 by omega]

theorem apply_turn (m : Nat) (mask : Nat → Nat → Bool) (a d x : Nat) :
    repeatMap (spin m) (weight mask (turn m mask (a+d) x / 6) a d) (turn m mask (a+d) x) =
      repeatMap (spin m) (weight mask (x/6) a (d+1)) x := by
  rw [turn_group,weight,turn]
  split
  · rw [repeatMap_first]
  · rfl

theorem flow_regular (a d : Nat) (off : ∀ j, j<d → sp (a+j)=false) (x : Nat) :
    flow m A sp mask (a+d) x =
      flow m A sp mask a (repeatMap (spin m) (weight mask (x/6) a d) x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [←Nat.add_assoc,flow,off d (by omega),ite_eq_right (by decide : ¬false=true),
      ih (fun j hj => off j (by omega)),apply_turn]

end IGrid.Closure
