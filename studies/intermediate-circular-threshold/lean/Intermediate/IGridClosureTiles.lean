import Intermediate.IGridClosureFlow

/-! The first f tiles of each circuit have special ends. The first I
are type I and the remaining f−I are type II. Each tile has Q batches.
The bit sp k always describes the end of batch k, never its start. -/
namespace IGrid.Closure

def second (J I f a : Nat) := decide (I ≤ a%J ∧ a%J < f)
def special (Q J f k : Nat) := decide ((k+1)%Q=0 ∧ k/Q%J < f)

def pos (B : Nat) (sp : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => pos B sp k + B + (sp k).toNat

variable {m A B Q J I f : Nat} {mask : Nat → Nat → Bool}
  {w : Nat → Fin (4*A+2)}

theorem second_per (J I f a : Nat) : second J I f (a+J)=second J I f a := by
  simp [second]

theorem special_per (hq : 0 < Q) (J f k : Nat) :
    special Q J f (k+J*Q) = special Q J f k := by
  unfold special
  rw [Nat.add_right_comm k (J*Q) 1,Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ hq,Nat.add_mod_right]

theorem special_rare (Q J f k : Nat) (on : special Q J f k = true) :
    (k+1)%Q=0 := (decide_eq_true_eq.mp on).1

theorem no_end (a j : Nat) (lt : j+1<Q) :
    special Q J f (a*Q+j)=false := by
  unfold special
  rw [Nat.add_assoc,Nat.mul_comm a Q,Nat.mul_add_mod,Nat.mod_eq_of_lt lt]
  simp

theorem at_end (hq : 0<Q) (a : Nat) :
    special Q J f (a*Q+(Q-1)) = decide (a%J < f) := by
  unfold special
  rw [Nat.add_assoc, Nat.sub_add_cancel (by omega : 1≤Q),Nat.mul_comm a Q,
    Nat.mul_add_mod,Nat.mod_self,Nat.mul_add_div hq,
    Nat.div_eq_of_lt (by omega : Q-1<Q),Nat.add_zero]
  simp

theorem pos_per {sp : Nat → Bool} {n : Nat}
    (per : ∀ i, sp (i+n)=sp i) (k : Nat) :
    pos B sp (k+n) = pos B sp k+pos B sp n := by
  induction k with
  | zero => simp [pos]
  | succ k ih =>
    rw [show k+1+n=k+n+1 by omega,pos,pos,ih,per]
    omega

theorem pos_inside (a d : Nat) (hd : d<Q) :
    pos B (special Q J f) (a*Q+d) = pos B (special Q J f) (a*Q)+d*B := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,pos,no_end _ _ hd,ih (by omega),Nat.succ_mul]
    simp [Nat.add_assoc]

theorem pos_total (hq : 0<Q) (fit : f≤J) :
    pos B (special Q J f) (J*Q) = J*(Q*B)+f := by
  have partialSum (a : Nat) (ha : a ≤ J) :
      pos B (special Q J f) (a*Q) = a*(Q*B) + min a f := by
    induction a with
    | zero => simp [pos]
    | succ a ih =>
      have e : (a+1)*Q = a*Q+(Q-1)+1 := by rw [Nat.succ_mul];omega
      have e' : (Q-1)*B+B = Q*B := by
        rw [←Nat.succ_mul, show (Q-1).succ=Q by omega]
      rw [e,pos,at_end hq,Nat.mod_eq_of_lt (by omega : a<J),
        pos_inside _ _ (by omega),ih (by omega),Nat.succ_mul]
      by_cases high : a < f
      · rw [decide_eq_true high];simp only [Bool.toNat_true];omega
      · rw [decide_eq_false high];simp only [Bool.toNat_false];omega
  rw [partialSum _ (Nat.le_refl _),Nat.min_eq_right fit]

def tile (m A J I f a x : Nat) :=
  if a%J < f then if I ≤ a%J then rho m A 5 x else seamPerm m A x else x

theorem tile_action (hq : 0<Q) (gs : Schedule m A Q (second J I f) w mask) (a x : Nat) :
    flow m A (special Q J f) mask ((a+1)*Q) x =
      flow m A (special Q J f) mask (a*Q) (tile m A J I f a x) := by
  have e : (a+1)*Q = a*Q+(Q-1)+1 := by rw [Nat.succ_mul];omega
  rw [e,flow,at_end hq,flow_regular (a*Q) (Q-1)
    (fun j hj => no_end _ _ (by omega)),apply_turn,Nat.sub_add_cancel (by omega : 1≤Q),
    repeat_spin,gs.net]
  apply congrArg
  unfold tile second
  by_cases hf : a%J < f
  · simp only [hf,decide_true,ite_true]
    by_cases hi : I ≤ a%J
    · simp only [hi,and_true,decide_true,ite_true,rho,revertGroup]
      split
      · exact spin3 _ _
      · rfl
    · simp [hi,repeatMap]
  · simp [hf,repeatMap]

end IGrid.Closure
