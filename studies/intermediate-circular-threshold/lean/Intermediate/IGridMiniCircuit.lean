import Intermediate.IGridClosureCircuit
import Intermediate.IGridScheduleMiniSpec
import Intermediate.IGridWord

/-! Sixteen batches encode a token. The physical circuit still uses
eight times its last parameter, hence the argument 2*T below. The
permutation calculation depends only on the unchanged tile net effect. -/
namespace IGrid
open Closure

namespace MiniClose
variable {m A h Q J I f t : Nat} {mask : Nat → Nat → Bool}
  {w : Nat → Fin (4*A+2)}

theorem edit_space (ha : 50 ≤ A) (pos : 0 < seamLen m A) :
    cut m A + 4 ≤ A+(A+1)%2 := by
  rw [cut,ite_eq_left pos]
  unfold seamLen at *
  split at pos <;> split <;> omega

theorem seamCycle_ge (m : Nat) (ha : 50 ≤ A) : 2 ≤ seamCycle m A := by
  unfold seamCycle
  split <;> omega

theorem pi_closed (sh : Grid.Shape m A h) (ha : 50 ≤ A) (x : Nat) :
    repeatMap (seamPerm m A) (seamCycle m A) x = x := by
  have := cut_bounds sh
  have := sh.min
  rw [seam_base,seamCycle]
  by_cases pos : 0 < seamLen m A
  · rw [ite_eq_left pos]
    exact edited (by omega) (edit_space ha pos) x
  · rw [ite_eq_right pos,Nat.sub_zero,cut,ite_eq_right pos]
    exact plain _ x

theorem rho_closed (sh : Grid.Shape m A h) (ha : 50 ≤ A) (ht : t+1<m) (x : Nat) :
    repeatMap (rho m A t) (seamCycle m A-1) x = x := by
  have := cut_bounds sh
  have := sh.min
  rw [rho_splice sh ht]
  apply inserted (by omega) (by omega) (by omega)
  intro y
  rw [seamCycle]
  by_cases pos : 0 < seamLen m A
  · have := edit_space ha pos
    rw [ite_eq_left pos]
    exact edited (by omega) (by omega) _
  · rw [ite_eq_right pos,Nat.sub_zero,cut,ite_eq_right pos]
    exact plain _ y

theorem tile_action (hq : 0<Q) (gs : MiniSchedule m A Q (second J I f) w mask) (a x : Nat) :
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

theorem segment (hq : 0<Q) (gs : MiniSchedule m A Q (second J I f) w mask)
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

theorem flow_total (sh : Grid.Shape m A h) (ha : 50 ≤ A) (hq : 0<Q)
    (gs : MiniSchedule m A Q (second J I f) w mask) (i j : Nat)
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

theorem realize {B L T : Nat} (sh : Grid.Shape m A h) (ha : 50≤A) (hq : 0<Q)
    (gs : MiniSchedule m A Q (second J I f) w mask) (wp : ∀ i,w (i+T)=w i)
    (i j : Nat) (hi : I=i*seamCycle m A) (hf : f=I+j*(seamCycle m A-1))
    (le : f≤J) (ht : J*Q=16*T) (len : J*(Q*B)+f=L) :
    Circuit m A B Q L (2*T) (special Q J f) mask
      (flow m A (special Q J f) mask) (pos B (special Q J f)) := by
  refine ⟨rfl,fun _ => rfl,?_,special_rare _ _ _,?_,?_,?_,?_,?_,?_⟩
  · intro k
    rw [show 8*(2*T)=J*Q by omega,pos_per (special_per hq J f),pos_total hq le,len]
  · intro k
    rw [show 8*(2*T)=J*Q by omega,special_per hq]
  · intro k x y _ _ eq
    exact flow_inj sh _ _ _ eq
  · exact flow_bound sh
  · intro k x off
    rw [flow,off,ite_eq_right (by decide : ¬false=true),turn]
  · intro k x on
    have yes := gs.last k (special_rare _ _ _ _ on)
    rw [flow,on,ite_eq_left rfl,turn,yes,ite_eq_left rfl]
  · intro k
    rw [show 8*(2*T)=J*Q by omega]
    exact flow_per (special_per hq J f)
      (gs.per J T ht (second_per _ _ _) wp)
      (flow_total sh ha hq gs i j hi hf le) k

end MiniClose

theorem mini_circuits {m A h B Q : Nat} (sh : Grid.Shape m A h) (ha : 50≤A)
    (hb : B=A*h) (hq : 0<Q) (div : 32 ∣ Q) :
    ∃ N : Nat, ∀ L : Nat, N ≤ L → ∃ (specialII sp : Nat → Bool) (J T : Nat),
      0<J ∧ 0<T ∧ 2 ∣ T ∧ J*Q=16*T ∧ (∀ i, specialII (i+J)=specialII i) ∧
      ∀ (w : Nat → Fin (4*A+2)) (mask : Nat → Nat → Bool),
        (∀ i, w (i+T)=w i) → MiniSchedule m A Q specialII w mask →
          ∃ P batch, Circuit m A B Q L (2*T) sp mask P batch := by
  have := sh.left
  have posB : 0<B := hb.symm ▸ Nat.mul_pos (by omega) (by omega)
  obtain ⟨N,valid⟩ := lengths (Q*B) (seamCycle m A) (Nat.mul_pos hq posB)
    (MiniClose.seamCycle_ge m ha)
  refine ⟨N,?_⟩
  intro L hl
  obtain ⟨i,j,k,pos,len⟩ := valid L hl
  let I := i*seamCycle m A
  let f := I+j*(seamCycle m A-1)
  let J := f+k
  obtain ⟨a,hq'⟩ := div
  let T := 2*(J*a)
  have ht : J*Q=16*T := by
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
  exact ⟨_,_,MiniClose.realize sh ha hq gs wp i j rfl rfl (by unfold J;omega) ht exact_len⟩

namespace MiniClose
variable {m A h B Q L T : Nat} {sp specialII : Nat → Bool}
  {P : Nat → Nat → Nat} {mask : Nat → Nat → Bool} {batch : Nat → Nat}
  {w : Nat → Fin (4*A+2)}
open Reading

theorem overlap (sh : Grid.Shape m A h) (C : Circuit m A B Q L (2*T) sp mask P batch)
    (gs : MiniSchedule m A Q specialII w mask) (large : A<B) (bp : 0<B)
    (k x : Nat) (hx : x<A) :
    word C h bp (batch k+B+(A-1-x)) = P k (if mask k (x/6) then spin m x else x) := by
  have prior : k+1+8*(2*T)-1=k+8*(2*T) := by omega
  cases e : sp k with
  | false =>
    have start : batch (k+1)=batch k+B := by simp [C.step,e]
    rw [← start,normal _ _ _ _ _ (by omega) (.inl (by rw [prior,C.sper,e])),
      first_row sh _ (by omega),show A-1-(A-1-x)=x by omega,C.ordinary k x e]
  | true =>
    have on := gs.last k (C.rare k e)
    rw [on,ite_eq_left rfl]
    by_cases front : x=A-1
    · rw [front,Nat.sub_self,Nat.add_zero,apply_word C h bp _ _
        (by simp [e]),label,ite_eq_left rfl]
    let j := A-1-x-1
    have start : batch (k+1)=batch k+B+1 := by simp [C.step,e]
    rw [show batch k+B+(A-1-x)=batch (k+1)+j by omega]
    by_cases early : j<seamLen m A
    · rw [apply_word C h bp _ _ (by omega),label,ite_eq_right (by omega),
        prior,C.sper,e,ite_eq_left ⟨rfl,early⟩,C.pper,show A-1-(j+1)=x by omega]
    rw [normal C h bp _ _ (by omega) (.inr (by omega)),first_row sh _ (by omega),
        C.extra _ _ e,show A-1-j=x+1 by omega,
        seamPerm_mid _ _ _ (by omega) (by omega),Nat.add_sub_cancel]

end MiniClose

variable {m A h B Q L T : Nat} {sp specialII : Nat → Bool}
  {P : Nat → Nat → Nat} {mask : Nat → Nat → Bool} {batch : Nat → Nat}
  {w : Nat → Fin (4*A+2)}

theorem mini_words (sh : Grid.Shape m A h) (hb : B=A*h) (ht : 0<T)
    (C : Circuit m A B Q L (2*T) sp mask P batch)
    (gs : MiniSchedule m A Q specialII w mask) :
    ∃ W : Nat → Nat, (∀ i, W (i+L)=W i) ∧ (∀ i, W i≤A) ∧
      (∀ k j, j<B → (sp (k+8*(2*T)-1)=false ∨ seamLen m A≤j) →
        W (batch k+j) = P k (slot A h (j/A) (A-1-j%A))) ∧
      (∀ k x, x<A → W (batch k+B+(A-1-x)) =
        P k (if mask k (x/6) then spin m x else x)) := by
  have := sh.left
  have := sh.min
  have := sh.low
  have large : A<B := by
    have := Nat.mul_le_mul_left A (show 2≤h by omega)
    rw [Nat.mul_two,←hb] at this
    omega
  have bp : 0<B := by omega
  exact ⟨_,Reading.periodic C (by omega) h bp,Reading.bounded C sh bp,Reading.normal C h bp,
    MiniClose.overlap sh C gs large bp⟩

end IGrid
