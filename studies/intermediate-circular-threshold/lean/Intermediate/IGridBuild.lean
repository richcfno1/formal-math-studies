import Intermediate.IGridWindow
import Intermediate.IGridSeamBound
import Intermediate.IGridSchedule
import Intermediate.IGridClosureCircuit
import Intermediate.IGridWord
import Intermediate.Threshold

namespace IGrid

variable {m A h B Q L T : Nat} {sp specialII : Nat → Bool}
    {mask : Nat → Nat → Bool} {P : Nat → Nat → Nat} {batch W : Nat → Nat}
    {w : Nat → Fin (4*A+2)}

theorem local_bound (sh : Grid.Shape m A h) (ha : 240 ≤ A) (hb : B=A*h)
    (hq : 128*A ≤ Q) (ht : 0 < T) (C : Circuit m A B Q L T sp mask P batch)
    (gs : Schedule m A Q specialII w mask) (R : Reading m A h B T sp mask P batch W)
    (per : ∀ i, W (i+L)=W i) (i p : Nat) (hp : 0<p) (sm : p<64*A*B)
    (eq : ∀ a, a<p/A+1 → W (i+a) = W (i+p+a)) : False := by
  have := sh.left
  have a0 : 0 < A := by omega
  have h0 : 0 < h := by omega
  have b0 : 0 < B := hb.symm ▸ Nat.mul_pos a0 h0
  obtain ⟨k,kp,prev,lo,hi⟩ := C.start (by omega) b0 ht i
  have prev' : sp (k+8*T-1) = false := by
    rw [show k+8*T-1=k-1+8*T by omega,C.sper,prev]
  let N := 100*A
  have space : N < Q := by unfold N; omega
  let start := k*B+(i+L-batch k)
  let V := fun x => W (batch k+(x-k*B))
  have le : k*B ≤ start := by unfold start; omega
  have upper : start+p+(p/A+1) ≤ (k+N+1)*B := by
    have bd : p/A < 64*B := (Nat.div_lt_iff_lt_mul a0).mpr
      (by rw [Nat.mul_right_comm 64]; exact sm)
    have AB := Nat.mul_le_mul_right B ha
    rw [Nat.mul_assoc 64] at sm
    unfold start N
    rw [Nat.succ_mul,Nat.add_mul,Nat.mul_assoc 100]
    omega
  have shifted (a : Nat) (lt : a<p/A+1) : V (start+a) = V (start+p+a) := by
    unfold V start
    rw [show batch k + (k*B+(i+L-batch k)+a-k*B) = i+a+L by omega,
        show batch k + (k*B+(i+L-batch k)+p+a-k*B) = i+p+a+L by omega,per,per,eq _ lt]
  by_cases special : ∃ D, D < N ∧ sp (k+D)=true
  · obtain ⟨D,dn,ex⟩ := special
    let E := N-D-1
    have de : k+D+1+E=k+N := by unfold E; omega
    have old (j : Nat) (l : k≤j) (r : j<k+D) : sp j=false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      have := C.one bad ex (by omega) (by omega)
      omega
    have new (j : Nat) (l : k+D+1≤j) (r : j<k+D+1+E) : sp j=false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      have := C.one bad ex (by omega) (by omega)
      omega
    have full := gs.last (k+D) (C.rare _ ex)
    have oldEnd := C.linear old
    have specialEnd := C.step (k+D)
    rw [ex,Bool.toNat_true] at specialEnd
    have cut : (k+D+1)*B=k*B+D*B+B := by rw [Nat.succ_mul,Nat.add_mul]
    apply seam_bound (W:=V) (C.plain gs.toGuards h _ _ old) (C.plain gs.toGuards h _ _ new)
      sh gs.toGuards ha hb full (fun x _ => C.extra _ x ex) _ _ _ start p hp sm le
      (by rw [de]; omega) shifted
    · intro x l r
      exact C.region R hb a0 h0 k D 0 old (Or.inl prev') x l r
    · intro x lt
      have next := R.next (k+D) (A-1-x) (by omega)
      rw [show A-1-(A-1-x)=x by omega, full,ite_eq_left rfl] at next
      unfold V
      rw [show batch k+((k+D+1)*B+x-k*B)=batch (k+D)+B+x by omega,next]
    · intro x l r
      have right := C.region R hb a0 h0 (k+D+1) E (seamLen m A) new
        (Or.inr (Nat.le_refl _)) x l r
      unfold V
      rw [show batch k+(x+1-k*B)=batch (k+D+1)+(x-(k+D+1)*B) by omega,right]
  · have plain (j : Nat) (l : k≤j) (r : j<k+N) : sp j=false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      exact special ⟨j-k,by omega,by rwa [Nat.add_sub_of_le l]⟩
    have all := C.region R hb a0 h0 k N 0 plain (Or.inl prev')
    have claim (a : Nat) (lt : a<p/A+1) :
        regularWord P A h (start+a) = regularWord P A h (start+p+a) := by
      rw [← all _ (by omega) (by omega),← all (start+p+a) (by omega) (by omega)]
      exact shifted a lt
    have bad := (regular_bound (C.plain gs.toGuards h k N plain) sh gs.toGuards ha hb
      start p (p/A+1) hp sm le upper claim).1
    omega

theorem build (m A h : Nat) (sh : Grid.Shape m A h) (ha : 240 ≤ A) :
    Intermediate.Upper (A+1) (A+1) A := by
  let B := A*h
  have left := sh.left
  have a0 : 0 < A := by omega
  obtain ⟨Q,hq,div,sched⟩ := schedule ha sh
  obtain ⟨N,ok⟩ := circuits sh ha (show B=A*h from rfl) (by omega) div
  refine ⟨N,fun L hl => ?_⟩
  obtain ⟨specialII,sp,J,T,_,ht,even,_,_,close⟩ := ok L hl
  obtain ⟨w,wp,safe⟩ := tokens A T (by omega) ht even
  obtain ⟨mask,gs⟩ := sched specialII w
  obtain ⟨P,batch,C⟩ := close w mask wp gs
  obtain ⟨W,per,bounded,raw,next⟩ := words sh rfl ht C gs
  have R : Reading m A h B T sp mask P batch W := ⟨raw,next⟩
  let f := fun i => (⟨W i,Nat.lt_succ_of_le (bounded i)⟩ : Fin (A+1))
  refine ⟨f,fun i => Fin.ext (per i),?_⟩
  intro i r p hr hp pl matchP
  apply Nat.le_of_not_lt
  intro bad
  rw [Nat.add_mul,Nat.one_mul] at bad
  have beyond : p/A < r-p := (Nat.div_lt_iff_lt_mul a0).mpr
    (by rw [Nat.mul_comm (r-p),Nat.mul_sub]; omega)
  have eq (j : Nat) (hj : j < p/A+1) : W (i+j)=W (i+p+j) :=
    congrArg Fin.val (matchP j (by omega))
  by_cases small : p<64*A*B
  · exact local_bound sh ha rfl hq ht C gs R per i p hp small eq
  have align := readAlign sh (show B=A*h from rfl) C.zero C.size gs.top gs.outside C.inj
    (fun k j hj hi => raw k j hi (Or.inr (Nat.le_trans (seamLen_le m A) (by omega)))) next eq
  have reach_le : reach m A ≤ A+1 := by
    have := sh.low
    unfold reach
    split <;> omega
  have hlt := Nat.lt_of_le_of_lt (Nat.zero_le _) beyond
  exact farToken (by omega) (by omega) (show B=A*h from rfl) reach_le ht C.zero C.size C.per
    gs.mark gs.recover safe align (by omega) (by omega) (by
      rw [Nat.mul_comm A]
      exact (Nat.div_lt_iff_lt_mul a0).mp (Nat.lt_succ_self _))

theorem large (n : Nat) (hn : 241 ≤ n) :
    Intermediate.Upper n n (n-1) := by
  have sh : Grid.Shape ((n-3)/6) (n-1) (n/2+1) := by constructor <;> omega
  have claim := build _ _ _ sh (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at claim

end IGrid
