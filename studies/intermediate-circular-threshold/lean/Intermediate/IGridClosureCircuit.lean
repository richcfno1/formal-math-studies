import Intermediate.IGridClosureTiles

/-!
# Closing a circuit

Use runs of seamCycle type-I tiles and seamCycle−1 type-II tiles,
then as many ordinary tiles as required. Both the batch permutation
and the physical displacement return after a circuit.
-/
namespace IGrid
namespace Closure

variable {m A h Q J I f : Nat} {mask : Nat → Nat → Bool}
  {w : Nat → Fin (4*A+2)}

theorem segment (hq : 0<Q) (gs : Schedule m A Q (second J I f) w mask)
    (a d : Nat) (F : Nat → Nat) (act : ∀ r, r<d → ∀ x, tile m A J I f (a+r) x=F x)
    (x : Nat) : flow m A (special Q J f) mask ((a+d)*Q) x =
      flow m A (special Q J f) mask (a*Q) (repeatMap F d x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc,tile_action hq gs,act d (by omega),repeatMap_first]
    exact ih (fun r hr => act r (by omega)) _

theorem multiples {F : Nat → Nat} {c : Nat} (cl : ∀ x, repeatMap F c x=x) (a x : Nat) :
    repeatMap F (a*c) x = x := by
  induction a with
  | zero => rw [Nat.zero_mul];rfl
  | succ a ih => rw [Nat.succ_mul,repeatMap_add,ih,cl]

theorem flow_total (sh : Grid.Shape m A h) (ha : 240 ≤ A) (hq : 0<Q)
    (gs : Schedule m A Q (second J I f) w mask) (i j : Nat)
    (hi : I=i*seamCycle m A) (hf : f=I+j*(seamCycle m A-1)) (le : f≤J) (x : Nat) :
    flow m A (special Q J f) mask (J*Q) x=x := by
  have high := sh.high
  have first (y : Nat) : flow m A (special Q J f) mask (I*Q) y=y := by
    have e := segment hq gs 0 I (seamPerm m A) (by
      intro r hr z
      rw [tile,Nat.zero_add,Nat.mod_eq_of_lt (by omega : r<J),
          ite_eq_left (by omega : r<f),ite_eq_right (by omega : ¬I≤r)]) y
    have cl : repeatMap (seamPerm m A) I y=y := by
      rw [hi]
      exact multiples (pi_closed sh ha) i y
    rw [Nat.zero_add,Nat.zero_mul,cl,flow] at e
    exact e
  have mid (y : Nat) : flow m A (special Q J f) mask (f*Q) y=y := by
    have e := segment hq gs I (f-I) (rho m A 5) (by
      intro r hr z
      rw [tile,Nat.mod_eq_of_lt (by omega : I+r<J),
          ite_eq_left (by omega : I+r<f),ite_eq_left (by omega : I≤I+r)]) y
    have cl : repeatMap (rho m A 5) (f-I) y=y := by
      rw [show f-I=j*(seamCycle m A-1) by omega]
      exact multiples (rho_closed sh ha (by omega : 5+1<m)) j y
    rw [Nat.add_sub_of_le (by omega : I≤f),cl,first] at e
    exact e
  have e := segment hq gs f (J-f) id (by
    intro r hr z
    rw [tile,Nat.mod_eq_of_lt (by omega : f+r<J),ite_eq_right (by omega : ¬f+r<f)]
    rfl) x
  rw [Nat.add_sub_of_le le,repeatMap_fixed (f:=id) (x:=x) rfl,mid] at e
  exact e

theorem realize {B L T : Nat} (sh : Grid.Shape m A h) (ha : 240≤A) (hq : 0<Q)
    (gs : Schedule m A Q (second J I f) w mask) (wp : ∀ i,w (i+T)=w i)
    (i j : Nat) (hi : I=i*seamCycle m A) (hf : f=I+j*(seamCycle m A-1))
    (le : f≤J) (ht : J*Q=8*T) (len : J*(Q*B)+f=L) :
    Circuit m A B Q L T (special Q J f) mask
      (flow m A (special Q J f) mask) (pos B (special Q J f)) := by
  refine ⟨rfl,fun _ => rfl,?_,special_rare _ _ _,?_,?_,?_,?_,?_,?_⟩
  · intro k
    rw [←ht,pos_per (special_per hq J f),pos_total hq le,len]
  · intro k
    rw [←ht,special_per hq]
  · intro k x y _ _ eq
    exact flow_inj sh _ _ _ eq
  · exact flow_bound sh
  · intro k x off
    rw [flow,off,ite_eq_right (by decide : ¬false=true),turn]
  · intro k x on
    have yes := gs.last k (special_rare _ _ _ _ on)
    rw [flow,on,ite_eq_left rfl,turn,yes,ite_eq_left rfl]
  · intro k
    rw [←ht]
    exact flow_per (special_per hq J f)
      (gs.per J T ht (second_per _ _ _) wp)
      (flow_total sh ha hq gs i j hi hf le) k

end Closure

open Closure

theorem circuits {m A h B Q : Nat} (sh : Grid.Shape m A h) (ha : 240≤A)
    (hb : B=A*h) (hq : 0<Q) (div : 16 ∣ Q) :
    ∃ N : Nat, ∀ L : Nat, N ≤ L → ∃ (specialII sp : Nat → Bool) (J T : Nat),
      0<J ∧ 0<T ∧ 2 ∣ T ∧ J*Q=8*T ∧ (∀ i, specialII (i+J)=specialII i) ∧
      ∀ (w : Nat → Fin (4*A+2)) (mask : Nat → Nat → Bool),
        (∀ i, w (i+T)=w i) → Schedule m A Q specialII w mask →
          ∃ P batch, Circuit m A B Q L T sp mask P batch := by
  have := sh.left
  have posB : 0<B := hb.symm ▸ Nat.mul_pos (by omega) (by omega)
  obtain ⟨N,valid⟩ := lengths (Q*B) (seamCycle m A) (Nat.mul_pos hq posB)
    (seamCycle_ge m ha)
  refine ⟨N,?_⟩
  intro L hl
  obtain ⟨i,j,k,pos,len⟩ := valid L hl
  let I := i*seamCycle m A
  let f := I+j*(seamCycle m A-1)
  let J := f+k
  obtain ⟨a,hq'⟩ := div
  let T := 2*(J*a)
  have ht : J*Q=8*T := by
    rw [hq',Nat.mul_left_comm]
    unfold T
    omega
  have jpos : 0<J := pos
  have tpos : 0<T := Nat.mul_pos (by decide) (Nat.mul_pos jpos (by omega))
  have exact_len : J*(Q*B)+f=L := by
    change (f+k)*(Q*B)+f=L
    change L=f*(Q*B+1)+k*(Q*B) at len
    rw [Nat.add_mul f k]
    rw [Nat.mul_succ f] at len
    omega
  refine ⟨second J I f,special Q J f,J,T,jpos,tpos,⟨J*a,rfl⟩,ht,second_per _ _ _,?_⟩
  intro w mask wp gs
  exact ⟨_,_,realize sh ha hq gs wp i j rfl rfl (by unfold J;omega) ht exact_len⟩

end IGrid
