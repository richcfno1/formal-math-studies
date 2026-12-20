import Intermediate.IGridOrdinaryBound

/-!
When crossing one exceptional end, the new column 6u+1 recovers
the old even slot 6u. Two or three neighbouring odd columns exclude
shorter displacements. Comparing the same column one row later
bounds every crossing independently of its displacement.
-/
namespace IGrid
open Grid
variable {α : Type} {P : Nat → Nat → α} {mask : Nat → Nat → Bool}
variable {m A h B k D E : Nat}

theorem Regular.frozen (G : Regular m A h B P mask k D)
    {a b x : Nat} (lo : k ≤ a) (ab : a ≤ b) (hi : b ≤ k+D)
    (hx : x≤A) (f : spin m x=x) : P b x = P a x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ab
  clear ab
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc,G.step _ _ (by omega) (by omega) hx,f,ite_self,ih (by omega)]

theorem Regular.pure (G : Regular m A h B P mask k D) (sh : Grid.Shape m A h)
    {a d x : Nat} (lo : k≤a) (hi : a+d≤k+D) (hx : x<6*m)
    (ev : d=0 ∨ (x/6)%2=0) : P (a+d) x = P a (spinN m d x) := by
  by_cases dz : d=0
  · subst d; rfl
  have := sh.low
  rw [G.at_weight sh lo hi (by omega : x≤A),Regular.even_weight mask a d _
    (fun k => G.evens k _ (by omega) (by omega))]

namespace Crossing
variable (G : Regular m A h B P mask k D) (H : Regular m A h B P mask (k+D+1) E)
variable (sh : Grid.Shape m A h)
variable (bridge : ∀ x, x≤A →
    P (k+D+1) x = P (k+D) (spin m (seamPerm m A x)))

private theorem spin_inside {u x : Nat} (d : Nat) (_hu : u<m)
    (lo : 6*u+2 ≤ x) (hi : x ≤ 6*u+5) :
    6*u+2 ≤ spinN m d x ∧ spinN m d x ≤ 6*u+5 := by
  induction d generalizing x with
  | zero => exact ⟨lo,hi⟩
  | succ d ih =>
    rw [spinN]
    apply ih <;> unfold spin <;> repeat' first | omega | split

include G H sh bridge in
private theorem transfer {a d e u x y : Nat} (lo : k≤a) (tail : a+d=k+D)
    (hf : e≤E) (ev : d+e=0 ∨ u%2=0) (hu : u+1<m)
    (hx : x≤A) (ly : 6*u+2≤y) (hy : y≤6*u+5)
    (eq : P a x = P (k+D+1+e) y) :
    x = spinN m (d+1) (spinN m e y-1) := by
  have := sh.low
  have sl := seamLen_le m A
  have ⟨zl,zh⟩ := spin_inside e (show u<m by omega) ly hy
  have w := spin_bound sh (show spinN m e y - 1 ≤ A by omega)
  have q := spin_group m (spinN m e y - 1)
  have mv := G.pure sh lo (show a+d≤k+D by omega)
    (show spin m (spinN m e y-1)<6*m by omega) (by omega)
  rw [tail] at mv
  rw [H.pure sh (by omega) (by omega) (by omega) (by omega),
    bridge _ (by omega),seamPerm_mid _ _ _ (by omega) (by omega),mv] at eq
  exact G.inj a _ _ hx (spinN_bound sh d w) eq

include G H sh bridge in
private theorem read0 {a b x u : Nat} (lo : k≤a) (top : a≤k+D)
    (bot : k+D+1≤b) (hi : b≤k+D+1+E) (hu : u+1<m)
    (hx : x≤A) (eq : P a x = P b (6*u+1)) : x=6*u := by
  have := sh.low
  have sl := seamLen_le m A
  have one : spin m (6*u+1) = 6*u+1 := by unfold spin; repeat' first | omega | split
  have zero : spin m (6*u) = 6*u := by unfold spin; repeat' first | omega | split
  rw [H.frozen (Nat.le_refl _) bot hi (by omega) one,bridge _ (by omega),
    seamPerm_mid _ _ _ (by omega) (by omega),show 6*u+1-1=6*u by omega,
    zero,G.frozen lo top (Nat.le_refl _) (by omega) zero] at eq
  exact G.inj a _ _ hx (by omega) eq

private theorem two_incompatible {d e u : Nat} (hu : u+1<m)
    (de : d+e≤2)
    (eq : 6*u+2=spinN m (d+1) (spinN m e (6*u+3)-1))
    (other : d+e≠0 → 6*u+4=spinN m (d+1) (spinN m e (6*u+5)-1)) :
    False := by
  have s2 : spin m (6*u+2) = 6*u+3 := by unfold spin; repeat' first | omega | split
  have s3 : spin m (6*u+3) = 6*u+5 := by unfold spin; repeat' first | omega | split
  have s4 : spin m (6*u+4) = 6*u+2 := by unfold spin; repeat' first | omega | split
  have s5 : spin m (6*u+5) = 6*u+4 := by unfold spin; repeat' first | omega | split
  rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl <;>
    rcases (show e=0 ∨ e=1 ∨ e=2 by omega) with rfl|rfl|rfl
  all_goals try omega
  all_goals
    simp only [spinN,s2,s3,s4,s5,show 6*u+3-1=6*u+2 by omega,
      show 6*u+4-1=6*u+3 by omega,show 6*u+5-1=6*u+4 by omega] at eq other
    omega


private theorem earlier {u x r a : Nat} (sh : Grid.Shape m A h)
    (hr : r<h) (hx : x<A) (ha : a=2 ∨ a=4) (hl : a≤x)
    (hu : u+1<m) (eq : IGrid.slot A h r (x-a)=6*u) :
    IGrid.slot A h r x=6*u+a := by
  have := sh.low
  have := sh.left
  have h1 := Grid.slot_range sh hr hx
  have h2 := Grid.slot_range sh hr (show x-a<A by omega)
  unfold IGrid.slot at *
  omega

include G H sh bridge in
private theorem local_conflict {a b u r z x s : Nat} (lo : k ≤ a) (top : a ≤ k+D)
    (bot : k+D+1≤b) (hi : b≤k+D+1+E) (hu : u+1<m)
    (hr : r<h) (hx : x<A) (ls : s≤x)
    (near : (s=2 ∧ b=a+1) ∨ (s=4 ∧ u%2=0 ∧ b≤a+3))
    (eq : ∀ l, l≤s →
      P a (IGrid.slot A h r (x-l)) = P b (IGrid.slot A h z (6*u+1+s-l))) :
    False := by
  have := sh.low
  have es : s=2 ∨ s=4 := by omega
  have pick (f : Nat) (hf : f≤s) (ev : f%2=0) :
      P a (IGrid.slot A h r (x-s+f)) = P b (6*u+1+f) := by
    have e := eq (s-f) (by omega)
    rw [show x-(s-f)=x-s+f by omega,show 6*u+1+s-(s-f)=6*u+1+f by omega] at e
    unfold IGrid.slot at e
    rwa [Grid.slot_odd (show (6*u+1+f)%2=1 by omega),
      Nat.min_eq_right (show 6*u+1+f≤A by omega)] at e
  have a0 := pick 0 (by omega) (by decide)
  simp only [Nat.add_zero] at a0
  have z0 := read0 G H sh bridge lo top bot hi hu (Nat.min_le_left _ _) a0
  have read (f : Nat) (hf : f≤s) (ft : f=2 ∨ f=4) :
      P a (6*u+f)=P b (6*u+1+f) := by
    have e := pick f hf (by omega)
    have t := earlier sh hr (show x-s+f<A by omega) ft (by omega) hu
      (by rwa [show x-s+f-f=x-s by omega])
    rwa [t] at e
  let d := k+D-a
  let e := b-(k+D+1)
  have de : d+e≤2 := by unfold d e; omega
  have tail : a+d=k+D := by unfold d; omega
  have right : k+D+1+e=b := by unfold e; omega
  have act : d+e=0 ∨ u%2=0 := by omega
  apply two_incompatible hu de
  · apply transfer G H sh bridge lo tail (by omega) act hu (by omega) (by omega) (by omega)
    rw [right]; exact read 2 (by omega) (.inl rfl)
  · intro hh
    apply transfer G H sh bridge lo tail (by omega) act hu (by omega) (by omega) (by omega)
    rw [right]; exact read 4 (by omega) (.inr rfl)

private theorem batch_gap {i j bound : Nat} (bp : 0<B)
    (lt : j<i+bound*B) : j/B ≤ i/B+bound := by
  have e : j/B ≤ (i+bound*B)/B := Nat.div_le_div_right (Nat.le_of_lt lt)
  rwa [Nat.add_mul_div_right _ _ bp] at e


variable (hb : B=A*h)

private theorem bounds {i j : Nat} (bp : 0<B)
    (li : k*B≤i) (ui : i<(k+D+1)*B)
    (lj : (k+D+1)*B≤j) (uj : j<(k+D+1+E+1)*B) :
    k≤i/B ∧ i/B≤k+D ∧ k+D+1≤j/B ∧ j/B≤k+D+1+E := by
  have := (Nat.le_div_iff_mul_le bp).mpr li
  have := (Nat.div_lt_iff_lt_mul bp).mpr ui
  have := (Nat.le_div_iff_mul_le bp).mpr lj
  have := (Nat.div_lt_iff_lt_mul bp).mpr uj
  omega

include G H sh bridge hb in
private theorem reject {i j u s : Nat}
    (li : k*B≤i) (ui : i+s<(k+D+1)*B) (lj : (k+D+1)*B≤j)
    (uj : j+s<(k+D+1+E+1)*B) (hu : u+1<m)
    (near : (s=2 ∧ j<i+B) ∨ (s=4 ∧ u%2=0 ∧ j<i+3*B))
    (lx : s≤col A i) (cy : col A j=6*u+1+s)
    (eq : ∀ a, a≤s → regularWord P A h (i+a) = regularWord P A h (j+a)) :
    False := by
  have := sh.low
  have := sh.left
  have ap : 0<A := by omega
  have hp : 0<h := by omega
  have bp : 0<B := hb.symm ▸ Nat.mul_pos ap hp
  have ⟨lo,top,bot,hi⟩ := bounds (k:=k) (D:=D) (E:=E) (i:=i) (j:=j) bp li
    (by omega) lj (by omega)
  apply local_conflict G H sh bridge (r:=i/A%h) (z:=j/A%h)
    lo top bot hi hu (Nat.mod_lt _ hp) (Grid.col_lt i ap) lx
  · rcases near with ⟨es,hj⟩ | ⟨es,ev,hj⟩
    · have := batch_gap bp (show j<i+1*B by omega)
      exact .inl ⟨es,by omega⟩
    · exact .inr ⟨es,ev,batch_gap bp hj⟩
  intro a ha
  have ⟨d1,c1⟩ := same_row (i:=i) (j:=a) ap (by omega)
  have ⟨d2,c2⟩ := same_row (i:=j) (j:=a) ap (by omega)
  have w := eq a ha
  change P ((i+a)/A/h) (IGrid.slot A h ((i+a)/A%h) (col A (i+a))) =
    P ((j+a)/A/h) (IGrid.slot A h ((j+a)/A%h) (col A (j+a))) at w
  rwa [d1,d2,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←hb,
    show col A (i+a)=col A i-a by omega,
    show col A (j+a)=6*u+1+s-a by omega] at w

include G H sh bridge hb in
private theorem recover {i j u : Nat}
    (li : k*B≤i) (ui : i<(k+D+1)*B) (lj : (k+D+1)*B≤j)
    (uj : j<(k+D+1+E+1)*B) (hu : u+1<m)
    (cy : col A j=6*u+1)
    (eq : regularWord P A h i = regularWord P A h j) :
    Grid.slot h (i/A%h) (col A i) = 6*u := by
  have := sh.low
  have := sh.left
  have ap : 0<A := by omega
  have hp : 0<h := by omega
  have bp : 0<B := hb.symm ▸ Nat.mul_pos ap hp
  have ⟨lo,top,bot,hi⟩ := bounds bp li ui lj uj
  change P (i/A/h) (IGrid.slot A h (i/A%h) (col A i)) =
    P (j/A/h) (IGrid.slot A h (j/A%h) (col A j)) at eq
  unfold IGrid.slot at eq
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←hb,cy,
    Grid.slot_odd (show (6*u+1)%2=1 by omega),
    Nat.min_eq_right (by omega : 6*u+1≤A)] at eq
  have e := read0 G H sh bridge lo top bot hi hu (Nat.min_le_left _ _) eq
  omega


include G H sh bridge hb in
theorem bound (ha : 240 ≤ A) (i j p s : Nat) (shift : i+p=j+1)
    (li : k*B≤i) (ui : i+s≤(k+D+1)*B) (lj : (k+D+1)*B≤j)
    (uj : j+s≤(k+D+1+E+1)*B)
    (eq : ∀ a, a<s → regularWord P A h (i+a) = regularWord P A h (j+a)) :
    (p<B → s≤26) ∧ (p<3*B → s≤40) ∧ s≤A+18 := by
  refine ⟨?_,?_,?_⟩
  · intro hp
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨a,u,la,hu,lx,cy⟩ := find_pair sh ha i j
    apply reject G H sh bridge hb (i:=i+a) (j:=j+a) (s:=2)
      (by omega) (by omega) (by omega) (by omega) hu (.inl ⟨rfl,by omega⟩) lx cy
    intro l hl
    rw [Nat.add_assoc,Nat.add_assoc j]
    exact eq _ (by omega)
  · intro hp
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨a,u,la,hu,ev,lx,cy⟩ := find_triple sh ha i j
    apply reject G H sh bridge hb (i:=i+a) (j:=j+a) (s:=4)
      (by omega) (by omega) (by omega) (by omega) hu (.inr ⟨rfl,ev,by omega⟩) lx cy
    intro l hl
    rw [Nat.add_assoc,Nat.add_assoc j]
    exact eq _ (by omega)
  apply Nat.le_of_not_lt
  intro bad
  have := sh.left
  have ap : 0<A := by omega
  have hp : 0<h := by omega
  obtain ⟨a,u,la,hu,cy⟩ := see_first sh j
  have e1 := recover G H sh bridge hb (i:=i+a) (j:=j+a)
    (by omega) (by omega) (by omega) (by omega) hu cy (eq a (by omega))
  have e2 : Grid.slot h ((i+a+A)/A%h) (col A (i+a+A)) = 6*u := by
    apply recover G H sh bridge hb (j:=j+a+A)
      (by omega) (by omega) (by omega) (by omega) hu
    · simpa only [Nat.mul_one] using
        (Grid.shift_col (A:=A) (j+a) 1).trans cy
    rw [Nat.add_assoc,Nat.add_assoc j]
    exact eq _ (by omega)
  have c : col A (i+a+A) = col A (i+a) := by
    simpa only [Nat.mul_one] using Grid.shift_col (A:=A) (i+a) 1
  rw [c,Nat.add_div_right _ ap] at e2
  have hx := col_lt (i+a) ap
  have s1 := Grid.slot_range sh (Nat.mod_lt ((i+a)/A) hp) hx
  have s2 := Grid.slot_range sh (Nat.mod_lt ((i+a)/A+1) hp) hx
  have row := Nat.mod_lt ((i+a)/A) hp
  have change : ((i+a)/A+1)%h=(i+a)/A%h+1 ∨
      ((i+a)/A+1)%h+h=(i+a)/A%h+1 := by
    have := Grid.two_rows (R:=(i+a)/A) (show 1<h by omega)
    omega
  omega

end Crossing
end IGrid
