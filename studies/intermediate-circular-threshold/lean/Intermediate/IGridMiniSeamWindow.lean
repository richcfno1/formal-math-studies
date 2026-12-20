import Intermediate.IGridMiniSeamRange
import Intermediate.IGridSeamWindow
import Intermediate.IGridMiniCross
import Intermediate.IGridMiniRegular

namespace IGrid
namespace MiniWindow
variable {α : Type} {P : Nat → Nat → α} {mask : Nat → Nat → Bool}
variable {m A h B k D E : Nat} {W : Nat → α}

variable (G : MiniRegular m A h B P mask k D) (H : MiniRegular m A h B P mask (k+D+1) E)
    (sh : Grid.Shape m A h) (gs : MiniGuards m A mask) (ha : 50≤A) (hb : B=A*h)
    (full : ∀ u, mask (k+D) u=true)
    (hd : 1≤D) (he : 1≤E)
    (prev : ∀ u,u<m → mask (k+D-1) u = decide (u≠6 ∧ (u≠8 ∨ A<64)))
    (next : ∀ u,u<m → mask (k+D+1) u=true)
    (bridge : ∀ x, x≤A → P (k+D+1) x = P (k+D) (spin m (seamPerm m A x)))
    (old : ∀ x, k*B≤x → x<(k+D+1)*B → W x=regularWord P A h x)
    (mid : ∀ x, x<A → W ((k+D+1)*B+x)=P (k+D) (spin m (A-1-x)))
    (new : ∀ x, (k+D+1)*B+seamLen m A ≤ x → x<(k+D+1+E+1)*B →
      W (x+1)=regularWord P A h x)

theorem local_row {i a x : Nat} (ap : 0<A) (hp : 0<h) (hb : B=A*h)
    (eq : i=a*B+x) (lt : x<B) :
    regularWord P A h i = P a (slot A h (x/A) (A-1-x%A)) := by
  have ht := (Nat.div_lt_iff_lt_mul ap).mpr (show x<h*A by rw [Nat.mul_comm,←hb]; exact lt)
  rw [eq,Nat.mul_comm a B,hb,Nat.mul_assoc,regularWord,
    Nat.mul_add_div ap,Nat.mul_add_mod,Nat.mul_add_div hp,
    Nat.mul_add_mod,Nat.div_eq_of_lt ht,Nat.mod_eq_of_lt ht,Nat.add_zero]

include G sh gs ha hb full old mid in
theorem left_only (i p : Nat) (hp : 0<p) (sm : p<50*A*B)
    (lo : k*B≤i) (hi : i+p+(p/A+1) ≤ (k+D+1)*B+A)
    (eq : ∀ a, a<p/A+1 → W (i+a)=W (i+p+a)) : False := by
  let P' := fun a x => if a=k+D+1 then P (k+D) (spin m x) else P a x
  have G' : MiniRegular m A h B P' mask k (D+1) := by
    refine ⟨?_,?_,G.first,G.next⟩
    · intro a x y hx hy ex
      unfold P' at ex
      split at ex
      · exact spin_inj m (G.inj _ _ _ (spin_bound sh hx) (spin_bound sh hy) ex)
      · exact G.inj _ _ _ hx hy ex
    · intro a x la ua hx
      unfold P'
      by_cases ah : a=k+D
      · subst a
        rw [ite_eq_left rfl,ite_eq_right (by omega),full,ite_eq_left rfl]
      · rw [ite_eq_right (by omega),ite_eq_right (by omega),G.step _ _ la (by omega) hx]
  have := sh.left
  have ap : 0<A := by omega
  have hp' : 0<h := by omega
  have hB : A≤B := hb.symm ▸ Nat.le_mul_of_pos_right A hp'
  have bp : 0<B := by omega
  have read (x : Nat) (lx : k*B≤x) (hx : x<(k+D+1)*B+A) :
      W x = regularWord P' A h x := by
    by_cases before : x<(k+D+1)*B
    · have ux := (Nat.div_lt_iff_lt_mul bp).mpr before
      rw [old x lx before,regularWord,regularWord,Nat.div_div_eq_div_mul,←hb]
      exact (ite_eq_right (show x/B ≠ k+D+1 by omega)).symm
    let y := x-(k+D+1)*B
    have he : x=(k+D+1)*B+y := by unfold y; omega
    have ya : y<A := by omega
    rw [local_row ap hp' hb he (by omega),he,mid _ ya,Nat.div_eq_of_lt ya,Nat.mod_eq_of_lt ya]
    have local0 : slot A h 0 (A-1-y)=A-1-y := by
      unfold slot Grid.slot
      simp only [Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (show A-1-y < 2*h by omega),ite_self]
      omega
    rw [local0]
    exact (ite_eq_left rfl).symm
  have high : i+p+(p/A+1)≤(k+(D+1)+1)*B := by
    rw [show k+(D+1)+1=(k+D+1)+1 by omega,Nat.add_mul,Nat.one_mul]; omega
  have bad := (mini_bound G' sh gs ha hb i p (p/A+1) hp sm lo high (by
    intro a la
    rw [← read _ (by omega) (by omega),← read _ (by omega) (by omega)]
    exact eq a la)).1
  omega

include H sh gs ha hb new in
theorem right_only (i p : Nat) (hp : 0<p) (sm : p<50*A*B)
    (lo : (k+D+1)*B+seamLen m A+1 ≤ i) (hi : i+p+(p/A+1) ≤ (k+D+1+E+1)*B+1)
    (eq : ∀ a, a<p/A+1 → W (i+a)=W (i+p+a)) : False := by
  have bad := (mini_bound H sh gs ha hb (i-1) p (p/A+1) hp sm (by omega) (by omega) (by
    intro a la
    rw [← new _ (by omega) (by omega),← new _ (by omega) (by omega),
      show i-1+a+1=i+a by omega,show i-1+p+a+1=i+p+a by omega]
    exact eq a la)).1
  omega




open SeamMini

private theorem unspin_bound (sh : Grid.Shape m A h) {x : Nat} (hx : x ≤ A) :
    unspin m x ≤ A := by
  have := sh.low
  unfold unspin
  repeat' first | omega | split

include G sh hd prev in
private theorem older_eq {x : Nat} (hx : x≤A) :
    P (k+D-1) x = P (k+D) (spin m (early m A x)) := by
  have e : k+D-1+1 = k+D := by omega
  unfold early
  rw [spin_unspin]
  by_cases l : x/6<m
  · have hprev := prev _ l
    change mask (k+D-1) (x/6) = prevOn A (x/6) at hprev
    by_cases mv : prevOn A (x/6)=true
    · have gu := spin_group m (unspin m x)
      rw [spin_unspin] at gu
      have step := G.step (k+D-1) (unspin m x) (by omega) (by omega) (unspin_bound sh hx)
      rw [e,←gu,hprev,mv,spin_unspin,ite_eq_left rfl] at step
      rw [ite_eq_left mv,step]
    · have step := G.step (k+D-1) x (by omega) (by omega) hx
      rw [e,hprev,ite_eq_right mv] at step
      rw [ite_eq_right mv,step]
  · have step := G.step (k+D-1) x (by omega) (by omega) hx
    have sp : spin m x=x := by unfold spin; exact ite_eq_right (by omega)
    have us : unspin m x=x := by unfold unspin; exact ite_eq_right (by omega)
    rw [e,sp,ite_self] at step
    rw [us,ite_self,step]

include H sh he next bridge in
private theorem newer_eq {x : Nat} (hx : x≤A) :
    P (k+D+1+1) x = P (k+D) (spin m (seamPerm m A (spin m x))) := by
  rw [H.step _ _ (by omega) (by omega) hx]
  by_cases l : x/6<m
  · rw [next _ l,ite_eq_left rfl,bridge _ (spin_bound sh hx)]
  · have sp : spin m x=x := by unfold spin; exact ite_eq_right (by omega)
    rw [sp,ite_self,bridge _ hx]

include G sh ha hb hd prev old mid in
private theorem left_pair (x : Nat) (lo : k*B≤x) (i : Nat)
    (eq : x+2*B=(k+D+1)*B+i) (hi : i≤2*B+9) :
    W x=P (k+D) (spin m (oldTwo m A h B i)) := by
  have := sh.left
  have ap : 0<A := by omega
  have hp : 0<h := by omega
  have e0 : (k+D+1)*B=(k+D)*B+B := by rw [Nat.add_mul,Nat.one_mul]
  have e1 : (k+D-1)*B+B=(k+D)*B := by
    rw [←Nat.succ_mul,show (k+D-1).succ=k+D by omega]
  unfold oldTwo
  by_cases lt : i<B
  · rw [ite_eq_left lt, old _ lo (by omega),
      local_row ap hp hb (show x=(k+D-1)*B+i by omega) lt,older_eq G sh hd prev
        (show slot A h (i/A) (A-1-i%A) ≤ A from Nat.min_le_left _ _)]
    rfl
  rw [ite_eq_right lt]
  by_cases lt2 : i<2*B
  · rw [ite_eq_left lt2, old _ lo (by omega),
      local_row ap hp hb (show x=(k+D)*B+(i-B) by omega) (by omega), localLabel,spin_unspin]
  rw [ite_eq_right lt2,show x=(k+D+1)*B+(i-2*B) by omega,mid _ (by omega)]

include H sh ha hb he next new bridge in
private theorem right_pair (x : Nat) (j : Nat)
    (eq : x=(k+D+1)*B+1+j) (lo : seamLen m A ≤ j) (hi : j<2*B) :
    W x=P (k+D) (spin m (newTwo m A h B j)) := by
  have := sh.left
  have ap : 0<A := by omega
  have hp : 0<h := by omega
  have ub := Nat.mul_le_mul_right B (show k+D+1+2≤k+D+1+E+1 by omega)
  rw [Nat.add_mul (k+D+1) 2,Nat.two_mul] at ub
  rw [show x=(k+D+1)*B+j+1 by omega,new _ (by omega) (by omega)]
  unfold newTwo
  by_cases lt : j<B
  · rw [ite_eq_left lt,local_row ap hp hb rfl lt,slot,bridge _ (Nat.min_le_left _ _)]
    rfl
  rw [ite_eq_right lt,local_row ap hp hb
    (show (k+D+1)*B+j=(k+D+1+1)*B+(j-B) by rw [Nat.add_mul (k+D+1) 1,Nat.one_mul];omega)
    (by omega),slot,newer_eq H sh he next bridge (Nat.min_le_left _ _)]
  rfl

private theorem oldTwo_le (sh : Grid.Shape m A h) (B i : Nat) :
    oldTwo m A h B i ≤ A := by
  unfold oldTwo
  split
  · unfold localLabel early
    apply unspin_bound sh
    split
    · exact unspin_bound sh (Nat.min_le_left _ _)
    · exact Nat.min_le_left _ _
  split
  · exact unspin_bound sh (Nat.min_le_left _ _)
  omega

private theorem newTwo_le (sh : Grid.Shape m A h) (B j : Nat) :
    newTwo m A h B j ≤ A := by
  unfold newTwo
  split
  · exact seamPerm_bound _ (Nat.min_le_left _ _)
  · exact seamPerm_bound _ (spin_bound sh (Nat.min_le_left _ _))

include G H sh ha hb hd he prev next old mid new bridge in
private theorem two_cross (hi : A<128) (i p : Nat) (hp : 0<p) (sm : p<46*A)
    (lo : k*B≤i) (start : i≤(k+D+1)*B+seamLen m A)
    (stop : (k+D+1)*B+A < i+p+(p/A+1))
    (eq : ∀ a, a<p/A+1 → W (i+a)=W (i+p+a)) : False := by
  have ap : 0<A := by omega
  have d := (Nat.div_lt_iff_lt_mul ap).mpr sm
  have sl := seamLen_le m A
  have := sh.left
  have := sh.high
  have := sh.low
  have bl : 26*A ≤ B := by
    rw [hb,Nat.mul_comm A]; exact Nat.mul_le_mul_right _ (by omega)
  let l := i+2*B-(k+D+1)*B
  let r := i+p-((k+D+1)*B+1)
  have le : i+2*B=(k+D+1)*B+l := by unfold l; omega
  have re : i+p=(k+D+1)*B+1+r := by unfold r; omega
  have sr : seamLen m A ≤ r := by unfold seamLen;split <;> omega
  have dl := Nat.div_mul_le_self p A
  have du := Nat.div_add_mod p A
  have rem := Nat.mod_lt p ap
  rw [Nat.mul_comm] at dl
  apply SeamMini.range sh hb ha hi
  refine ⟨l,r,p,p/A,by omega,by omega,by omega,hp,by omega,dl,
    by rw [Nat.mul_add,Nat.mul_one];omega,?_⟩
  intro a a4 ad
  have e := eq a (by omega)
  rw [left_pair G sh ha hb hd prev old mid _ (by omega) (l+a) (by omega) (by omega),
      right_pair H sh ha hb he next bridge new _ (r+a) (by omega) (by omega) (by omega)] at e
  exact spin_inj m (G.inj _ _ _ (spin_bound sh (oldTwo_le sh B (l+a)))
    (spin_bound sh (newTwo_le sh B (r+a))) e)

include G H sh ha hb hd he prev next old mid new bridge in
theorem short_cross (i p : Nat) (hp : 0<p) (sm : p<42*A ∨ (A<128 ∧ p<46*A))
    (lo : k*B≤i) (start : i≤(k+D+1)*B+seamLen m A)
    (stop : (k+D+1)*B+A < i+p+(p/A+1))
    (eq : ∀ a, a<p/A+1 → W (i+a)=W (i+p+a)) : False := by
  by_cases small : A<128
  · exact two_cross G H sh ha hb hd he prev next bridge old mid new small i p hp (by omega)
      lo start stop eq
  exact Window.short_cross_aux sh (by omega) hb bridge old mid new G.inj i p hp (by omega)
    lo start stop eq

end MiniWindow
end IGrid
