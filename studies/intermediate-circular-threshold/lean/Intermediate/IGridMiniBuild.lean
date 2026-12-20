import Intermediate.IGridWindow
import Intermediate.IGridMiniFar
import Intermediate.IGridMiniRegular
import Intermediate.IGridScheduleMini
import Intermediate.Threshold

namespace IGrid

variable {m A h B Q L T : Nat} {sp specialII : Nat → Bool}
    {mask : Nat → Nat → Bool} {P : Nat → Nat → Nat} {batch W : Nat → Nat}
    {w : Nat → Fin (4*A+2)}

def MiniBridge (m A h B : Nat) : Prop :=
  ∀ {k D E : Nat} {P : Nat → Nat → Nat} {mask : Nat → Nat → Bool} {W : Nat → Nat},
    MiniRegular m A h B P mask k D → MiniRegular m A h B P mask (k+D+1) E →
    Grid.Shape m A h → MiniGuards m A mask → 50≤A → B=A*h →
    (∀ u, mask (k+D) u=true) → 1≤D → 1≤E →
    (∀ u, u<m → mask (k+D-1) u=decide (u≠6 ∧ (u≠8 ∨ A<64))) →
    (∀ u, u<m → mask (k+D+1) u=true) →
    (∀ x,x≤A → P (k+D+1) x = P (k+D) (spin m (seamPerm m A x))) →
    (∀ x, k*B≤x → x<(k+D+1)*B → W x=regularWord P A h x) →
    (∀ x, x<A → W ((k+D+1)*B+x)=P (k+D) (spin m (A-1-x))) →
    (∀ x, (k+D+1)*B+seamLen m A ≤ x → x<(k+D+1+E+1)*B →
      W (x+1)=regularWord P A h x) →
    ∀ i p : Nat, 0<p → p<50*A*B → k*B≤i → i+p+(p/A+1) ≤ (k+D+1+E+1)*B+1 →
    (∀ a, a<p/A+1 → W (i+a)=W (i+p+a)) → False

theorem Circuit.plainMini (C : Circuit m A B Q L T sp mask P batch)
    (gs : MiniGuards m A mask) (h k D : Nat)
    (ord : ∀ j, k ≤ j → j < k+D → sp j=false) :
    MiniRegular m A h B P mask k D :=
  ⟨C.inj, fun u x l r _ => C.ordinary u x (ord u l r), gs.first, gs.next⟩

theorem Circuit.startMini (C : Circuit m A B Q L T sp mask P batch)
    (hq : 4 ≤ Q) (hb : 0 < B) (ht : 0 < T) (i : Nat) :
    ∃ k, 0 < k ∧ sp (k-1)=false ∧ sp k=false ∧ batch k ≤ i+L ∧ i+L < batch k+3*B+3 := by
  obtain ⟨k,kp,prev,lo,hi⟩ := C.start (by omega) hb ht i
  by_cases done : sp k=false
  · exact ⟨k,kp,prev,done,lo,by omega⟩
  have now : sp k=true := by simpa using done
  have kp' : 1<k := by
    have := C.rare k now
    by_cases bad : k ≤ 1
    · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    omega
  have a := C.size (k-1)
  rw [Nat.sub_add_cancel (by omega)] at a
  refine ⟨k-1,by omega,?_,prev,by omega,by omega⟩
  apply Bool.eq_false_iff.mpr
  intro ex
  have := C.one ex now (by omega) (by omega)
  omega

theorem mini_local (bridge : MiniBridge m A h B) (sh : Grid.Shape m A h) (ha : 50 ≤ A) (hb : B=A*h)
    (hq : 64*A ≤ Q) (ht : 0 < T) (C : Circuit m A B Q L T sp mask P batch)
    (gs : MiniSchedule m A Q specialII w mask) (R : Reading m A h B T sp mask P batch W)
    (per : ∀ i, W (i+L)=W i) (i p : Nat) (hp : 0<p) (sm : p<50*A*B)
    (eq : ∀ a, a<p/A+1 → W (i+a) = W (i+p+a)) : False := by
  have := sh.left
  have a0 : 0 < A := by omega
  have h0 : 0 < h := by omega
  have b0 : 0 < B := hb.symm ▸ Nat.mul_pos a0 h0
  obtain ⟨k,kp,prev,first,lo,hi⟩ := C.startMini (by omega) b0 ht i
  have prev' : sp (k+8*T-1) = false := by
    rw [show k+8*T-1=k-1+8*T by omega,C.sper,prev]
  let N := 60*A
  have space : N < Q := by unfold N; omega
  let start := k*B+(i+L-batch k)
  let V := fun x => W (batch k+(x-k*B))
  have le : k*B ≤ start := by unfold start; omega
  have upper : start+p+(p/A+1) ≤ (k+N+1)*B := by
    have bd : p/A < 50*B := (Nat.div_lt_iff_lt_mul a0).mpr
      (by rw [Nat.mul_right_comm 50]; exact sm)
    have AB := Nat.mul_le_mul_right B ha
    rw [Nat.mul_assoc 50] at sm
    unfold start N
    rw [Nat.succ_mul,Nat.add_mul,Nat.mul_assoc 60]
    omega
  have shifted (a : Nat) (lt : a<p/A+1) : V (start+a) = V (start+p+a) := by
    unfold V start
    rw [show batch k + (k*B+(i+L-batch k)+a-k*B) = i+a+L by omega,
        show batch k + (k*B+(i+L-batch k)+p+a-k*B) = i+p+a+L by omega,per,per,eq _ lt]
  by_cases special : ∃ D, D < N ∧ sp (k+D)=true
  · obtain ⟨D,dn,ex⟩ := special
    let E := N-D
    have hd : 1≤D := by
      by_cases e : D=0
      · rw [e,Nat.add_zero,first] at ex; contradiction
      omega
    have de : k+D+1+E=k+N+1 := by unfold E; omega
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
    apply bridge (W:=V) (C.plainMini gs.toMiniGuards h _ _ old) (C.plainMini gs.toMiniGuards h _ _ new)
      sh gs.toMiniGuards ha hb full hd (by unfold E; omega)
      (gs.before (k+D) (by omega) (C.rare _ ex)) (gs.after (k+D) (C.rare _ ex))
      (fun x _ => C.extra _ x ex) _ _ _ start p hp sm le
      (by rw [de,Nat.succ_mul (k+N+1)]; omega) shifted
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
    have bad := (mini_bound (C.plainMini gs.toMiniGuards h k N plain) sh gs.toMiniGuards ha hb
      start p (p/A+1) hp sm le upper claim).1
    omega

theorem buildMini (m A h : Nat) (bridge : MiniBridge m A h (A*h)) (hi : A < 240) (sh : Grid.Shape m A h) (ha : 50 ≤ A) :
    Intermediate.Upper (A+1) (A+1) A := by
  let B := A*h
  have left := sh.left
  have a0 : 0 < A := by omega
  obtain ⟨Q,hq,div,sched⟩ := mini_schedule ha hi sh
  obtain ⟨N,ok⟩ := mini_circuits sh ha (show B=A*h from rfl) (by omega) div
  refine ⟨N,fun L hl => ?_⟩
  obtain ⟨specialII,sp,J,T,_,ht,even,_,_,close⟩ := ok L hl
  obtain ⟨w,wp,safe⟩ := tokens A T (by omega) ht even
  obtain ⟨mask,gs⟩ := sched specialII w
  obtain ⟨P,batch,C⟩ := close w mask wp gs
  obtain ⟨W,per,bounded,raw,next⟩ := mini_words sh rfl ht C gs
  have R : Reading m A h B (2*T) sp mask P batch W := ⟨raw,next⟩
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
  by_cases small : p<50*A*B
  · exact mini_local bridge sh ha rfl hq (by omega) C gs R per i p hp small eq
  have align := readAlign sh (show B=A*h from rfl) C.zero C.size gs.top gs.outside C.inj
    (fun k j hj hi => raw k j hi (Or.inr (Nat.le_trans (seamLen_le m A) (by omega)))) next eq
  have reach_le : reach m A ≤ A+1 := by
    have := sh.low
    unfold reach
    split <;> omega
  have hlt := Nat.lt_of_le_of_lt (Nat.zero_le _) beyond
  exact mini_far (by omega) (by omega) (show B=A*h from rfl) reach_le ht C.zero C.size (fun k => by rw [show k+16*T=k+8*(2*T) by omega,C.per])
    gs.mark gs.recover safe align (by omega) (by omega) (by
      rw [Nat.mul_comm A]
      exact (Nat.div_lt_iff_lt_mul a0).mp (Nat.lt_succ_self _))

end IGrid
