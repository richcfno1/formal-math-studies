import Intermediate.IGridSeamShort
import Intermediate.IGridSeamCross
import Intermediate.IGridRegular

namespace IGrid
namespace Window
variable {α : Type} {P : Nat → Nat → α} {mask : Nat → Nat → Bool}
variable {m A h B k D E : Nat} {W : Nat → α}

variable (G : Regular m A h B P mask k D) (H : Regular m A h B P mask (k+D+1) E)
    (sh : Grid.Shape m A h) (gs : Guards m A mask) (ha : 240≤A) (hlarge : 128 ≤ A) (hb : B=A*h)
    (full : ∀ u, mask (k+D) u=true)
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
theorem left_only (i p : Nat) (hp : 0<p) (sm : p<64*A*B)
    (lo : k*B≤i) (hi : i+p+(p/A+1) ≤ (k+D+1)*B+A)
    (eq : ∀ a, a<p/A+1 → W (i+a)=W (i+p+a)) : False := by
  let P' := fun a x => if a=k+D+1 then P (k+D) (spin m x) else P a x
  have G' : Regular m A h B P' mask k (D+1) := by
    refine ⟨?_,?_,G.evens⟩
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
  have bad := (regular_bound G' sh gs ha hb i p (p/A+1) hp sm lo high (by
    intro a la
    rw [← read _ (by omega) (by omega),← read _ (by omega) (by omega)]
    exact eq a la)).1
  omega

include H sh gs ha hb new in
theorem right_only (i p : Nat) (hp : 0<p) (sm : p<64*A*B)
    (lo : (k+D+1)*B+seamLen m A+1 ≤ i) (hi : i+p+(p/A+1) ≤ (k+D+1+E+1)*B+1)
    (eq : ∀ a, a<p/A+1 → W (i+a)=W (i+p+a)) : False := by
  have bad := (regular_bound H sh gs ha hb (i-1) p (p/A+1) hp sm (by omega) (by omega) (by
    intro a la
    rw [← new _ (by omega) (by omega),← new _ (by omega) (by omega),
      show i-1+a+1=i+a by omega,show i-1+p+a+1=i+p+a by omega]
    exact eq a la)).1
  omega


include sh hlarge hb old mid in
private theorem left_window (x : Nat) (lo : k*B≤x) (i : Nat)
    (eq : x+42*A=(k+D+1)*B+i) (hi : i≤42*A+8) :
    W x=P (k+D) (spin m (Local.prior m A h i)) := by
  have := sh.left
  have ap : 0<A := by omega
  have hp : 0<h := by omega
  unfold Local.prior
  split
  · rename_i ih
    have e : A*(h-42)+42*A=B := by
      rw [Nat.mul_comm 42,← Nat.mul_add,Nat.sub_add_cancel (by omega),← hb]
    rw [Nat.add_mul,Nat.one_mul] at eq
    rw [old _ lo (by rw [Nat.add_mul,Nat.one_mul];omega),
      local_row ap hp hb (show x=(k+D)*B+(A*(h-42)+i) by omega) (by omega),
      Nat.mul_add_div ap,Nat.mul_add_mod,spin_unspin]
  · let y := i-42*A
    have xp : x=(k+D+1)*B+y := by unfold y;omega
    rw [xp,mid _ (by unfold y;omega)]

include sh hlarge hb new bridge in
private theorem right_window (x : Nat) (j : Nat)
    (eq : x=(k+D+1)*B+1+j) (lo : seamLen m A ≤ j) (hi : j<43*A) :
    W x=P (k+D) (spin m (Local.after m A h j)) := by
  have := sh.left
  have ap : 0<A := by omega
  have hp : 0<h := by omega
  have lim : 43*A≤B := by
    rw [Nat.mul_comm 43, hb]; exact Nat.mul_le_mul_left _ (by omega)
  have ub := Nat.mul_le_mul_right B (show k+D+1+1≤k+D+1+E+1 by omega)
  rw [Nat.add_mul (k+D+1) 1,Nat.one_mul] at ub
  rw [show x=(k+D+1)*B+j+1 by omega,new _ (by omega) (by omega),
    local_row ap hp hb rfl (by omega : j<B),slot,bridge _ (Nat.min_le_left _ _)]
  rfl

include sh hlarge hb old mid new bridge in
theorem short_cross_aux (inj : ∀ u x y, x≤A → y≤A → P u x=P u y → x=y) (i p : Nat) (hp : 0<p) (sm : p<42*A)
    (lo : k*B≤i) (start : i≤(k+D+1)*B+seamLen m A)
    (stop : (k+D+1)*B+A < i+p+(p/A+1))
    (eq : ∀ a, a<p/A+1 → W (i+a)=W (i+p+a)) : False := by
  have ap : 0<A := by omega
  have d := (Nat.div_lt_iff_lt_mul ap).mpr sm
  have sl := seamLen_le m A
  let l := i+42*A-(k+D+1)*B
  let r := i+p-((k+D+1)*B+1)
  have le : i+42*A=(k+D+1)*B+l := by unfold l; omega
  have re : i+p=(k+D+1)*B+1+r := by unfold r; omega
  have dl := Nat.div_mul_le_self p A
  have du := Nat.div_add_mod p A
  have rem := Nat.mod_lt p ap
  rw [Nat.mul_comm] at dl
  apply Local.short128 sh hlarge
  refine ⟨l,r,p,p/A,by omega,by omega,by omega,hp,by omega,dl,
    by rw [Nat.mul_add,Nat.mul_one];omega,?_⟩
  intro a a3 ad
  have e := eq a (by omega)
  rw [left_window sh hlarge hb old mid _ (by omega) (l+a) (by omega) (by omega),
      right_window sh hlarge hb bridge new _ (r+a) (by omega) (by omega) (by omega)] at e
  have lh : Local.prior m A h (l+a)≤A := by
    have := sh.low
    unfold Local.prior
    split
    · have := Nat.min_le_left A (Grid.slot h (h-42+(l+a)/A) (A-1-(l+a)%A))
      unfold slot unspin
      repeat' first | omega | split
    · omega
  have rh : Local.after m A h (r+a)≤A := seamPerm_bound _ (Nat.min_le_left _ _)
  exact spin_inj m (inj _ _ _ (spin_bound sh lh) (spin_bound sh rh) e)

include G sh ha hb old mid new bridge in
theorem short_cross (i p : Nat) (hp : 0<p) (sm : p<42*A)
    (lo : k*B≤i) (start : i≤(k+D+1)*B+seamLen m A)
    (stop : (k+D+1)*B+A < i+p+(p/A+1))
    (eq : ∀ a, a<p/A+1 → W (i+a)=W (i+p+a)) : False :=
  short_cross_aux sh (by omega) hb bridge old mid new G.inj i p hp sm lo start stop eq

end Window
end IGrid
