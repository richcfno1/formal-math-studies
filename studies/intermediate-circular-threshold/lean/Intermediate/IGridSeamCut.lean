import Intermediate.IGridSeamMask
/-!
Deleting one full group while preserving the positions and slot paths
used by the first four comparisons of a short crossing.
-/
namespace IGrid.Local

def drop6 (g x : Nat) := if x<g then x else x-6

def keep (g x : Nat) : Prop := x<g ∨ g+6≤x

def avoid (A g x L : Nat) : Prop := (x<g ∨ g+L≤x) ∧ g+L≤x+A

structure Gap (A g : Nat) : Prop where
  lower : 6 ≤ g
  upper : g+15 ≤ A
  step : g%6=0
  width : 134 ≤ A

variable {A g h m : Nat}

set_option maxHeartbeats 5000000 in
theorem choose_gap (hA : 134 ≤ A) (x y l r : Nat) (hx : x<A) (hy : y<A) (lr : l+r≤103) :
    ∃ g, Gap A g ∧ avoid A g x l ∧ avoid A g y r := by
  let a := 6*(x/6+1)
  let b := 6*(y/6+1)
  have ha : x<a ∧ a≤x+6 ∧ a%6=0 := by unfold a; omega
  have hb : y<b ∧ b≤y+6 ∧ b%6=0 := by unfold b; omega
  have : (avoid A 6 x l ∧ avoid A 6 y r) ∨
      (a+15≤A ∧ avoid A a x l ∧ avoid A a y r) ∨
      (b+15≤A ∧ avoid A b x l ∧ avoid A b y r) := by
    unfold avoid; omega
  rcases this with e|⟨u,e⟩|⟨u,e⟩
  · exact ⟨6,⟨by decide,by omega,by decide,hA⟩,e⟩
  · exact ⟨a,⟨by omega,u,ha.2.2,hA⟩,e⟩
  · exact ⟨b,⟨by omega,u,hb.2.2,hA⟩,e⟩

def column (A i : Nat) := A-1-i%A

def reindex (A g i : Nat) := (A-6)*(i/A) + (A-6-1-drop6 g (column A i))

theorem place (gap : Gap A g) {i : Nat} (_hi : keep g (column A i)) :
    reindex A g i / (A-6) = i/A ∧
    column (A-6) (reindex A g i) = drop6 g (column A i) := by
  obtain ⟨gl,gu,_,ha⟩ := gap
  have h : drop6 g (column A i) < A-6 := by
    unfold drop6 column; split <;> omega
  have h' : A-6-1-drop6 g (column A i) < A-6 := by omega
  unfold reindex
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega : 0<A-6),Nat.div_eq_of_lt h']
  change _ ∧ A-6-1-(_ + _)% (A-6) = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h']
  omega

theorem place_sum (A i : Nat) (ha : 0 < A) :
    i + column A i + 1 = A*(i/A) + A := by
  unfold column
  have := Nat.div_add_mod i A
  have := Nat.mod_lt i ha
  omega

theorem next_place {i j : Nat} (hj : j<A) :
    (column A (i+j)+j = column A i ∧ (i+j)/A=i/A) ∨
    (column A (i+j)+j = column A i + A ∧ (i+j)/A=i/A+1) := by
  have ha : 0 < A := by omega
  have l := Nat.mod_lt i ha
  have e := Nat.mod_add_div i A
  unfold column
  by_cases a : i%A+j<A
  · left
    rw [show i+j=i%A+j+A*(i/A) by omega, Nat.add_mul_div_left _ _ ha,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a, Nat.div_eq_of_lt a]
    omega
  · right
    rw [show i+j=i%A+j-A+A*(i/A+1) by rw [Nat.mul_add,Nat.mul_one]; omega,
      Nat.add_mul_div_left _ _ ha,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : i%A+j-A<A),Nat.div_eq_of_lt (by omega : i%A+j-A<A)]
    omega

theorem reindex_add (gap : Gap A g) {i a : Nat} (ha : a ≤ 3)
    (h : ∀ j, j ≤ a → keep g (column A (i+j))) :
    reindex A g (i+a) = reindex A g i + a := by
  obtain ⟨gl,gu,_,w⟩ := gap
  have ha' := h a (by omega)
  have hz := h 0 (by omega)
  simp only [Nat.add_zero] at hz
  have x := show column A i < A by unfold column; omega
  have y := show column A (i+a) < A by unfold column; omega
  unfold keep at hz ha'
  unfold reindex drop6
  rcases next_place (i:=i) (show a<A by omega) with ⟨c,e⟩|⟨c,e⟩
  · rw [e]; split <;> split <;> omega
  · rw [e,Nat.mul_add,Nat.mul_one]; split <;> split <;> omega


def before (A g x u : Nat) : Prop := (x<g ∨ g+2*u+6≤x) ∧ g+2*u+6≤x+A

def later (A g x v : Nat) : Prop := (x+2*v<g ∨ g+6≤x) ∧ x+2*v<g+A

theorem protect_old (gap : Gap A g) {i a : Nat} (ha : a ≤ 3)
    (pr : avoid A g (column A i) (2*(42-i/A)+9)) :
    before A g (column A (i+a)) (42-(i+a)/A) := by
  obtain ⟨gl,gu,_,w⟩ := gap
  have e := next_place (i:=i) (show a<A by omega)
  have x := show column A i < A by unfold column; omega
  unfold avoid at pr
  unfold before
  omega

theorem protect_new (gap : Gap A g) {j a : Nat} (ha : a ≤ 3)
    (hj : j/A≤42) (pr : avoid A g ((column A j+2*(j/A)+1)%A) (2*(j/A)+10)) :
    later A g (column A (j+a)) ((j+a)/A) := by
  obtain ⟨gl,gu,_,w⟩ := gap
  have e := next_place (i:=j) (show a<A by omega)
  have y := show column A j < A by unfold column; omega
  have y' := show column A (j+a) < A by unfold column; omega
  unfold avoid at pr
  unfold later
  by_cases le : column A j+2*(j/A)+1 < A
  · rw [Nat.mod_eq_of_lt le] at pr
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : A ≤ column A j+2*(j/A)+1),
       Nat.mod_eq_of_lt (by omega : column A j+2*(j/A)+1-A<A)] at pr
    omega

theorem before.keep {x u : Nat} (b : before A g x u) : keep g x := by
  unfold before at b; unfold Local.keep; omega

theorem later.keep {x v : Nat} (b : later A g x v) : keep g x := by
  unfold later at b; unfold Local.keep; omega

private theorem back_formula (h A u x : Nat) (hx : x<2*h) (hu : u≤h)
    (ev : x%2=0) :
    slot A h (h-u) x = min A (if 2*u≤x then x-2*u else x+2*h-2*u) := by
  unfold slot
  rw [Grid.slot_even ev]
  split
  · rw [Nat.mod_eq_sub_mod (by omega : 2*h ≤ x+2*(h-u)),
      Nat.mod_eq_of_lt (by omega : x+2*(h-u)-2*h < 2*h)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : x+2*(h-u)<2*h)]
    omega

private theorem forward_formula (h A v x : Nat) (hx : x<2*h) (hv : v≤h)
    (ev : x%2=0) :
    slot A h v x = min A (if x+2*v<2*h then x+2*v else x+2*v-2*h) := by
  unfold slot
  rw [Grid.slot_even ev]
  split
  · rw [Nat.mod_eq_of_lt (by omega : x+2*v<2*h)]
  · rw [Nat.mod_eq_sub_mod (by omega : 2*h≤x+2*v),
      Nat.mod_eq_of_lt (by omega : x+2*v-2*h<2*h)]

theorem slot_back (gap : Gap A g) (sh : Grid.Shape m A h) {x u : Nat}
    (hx : x < A) (hu : u ≤ 42) (pr : before A g x u) :
    slot (A-6) (h-3) (h-3-u) (drop6 g x) = drop6 g (slot A h (h-u) x) ∧
    keep g (slot A h (h-u) x) := by
  obtain ⟨gl,gu,_,w⟩ := gap
  have := sh.left
  unfold before at pr
  unfold keep
  have dx : drop6 g x < A-6 := by unfold drop6; split <;> omega
  have de : drop6 g x % 2 = x%2 := by unfold drop6; split <;> omega
  by_cases ho : x%2=1
  · unfold slot
    rw [Grid.slot_odd ho,Grid.slot_odd (show drop6 g x%2=1 by omega)]
    rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
    omega
  rw [back_formula _ _ _ _ (by omega) (by omega) (by omega),
      back_formula _ _ _ _ (by omega) (by omega) (by omega)]
  unfold drop6
  repeat' first | omega | split

theorem slot_forward (gap : Gap A g) (sh : Grid.Shape m A h) {x v : Nat}
    (hx : x < A) (hv : v ≤ 42) (pr : later A g x v) :
    slot (A-6) (h-3) v (drop6 g x) = drop6 g (slot A h v x) ∧
    keep g (slot A h v x) := by
  obtain ⟨gl,gu,_,w⟩ := gap
  have := sh.left
  unfold later at pr
  unfold keep
  have dx : drop6 g x < A-6 := by unfold drop6; split <;> omega
  have de : drop6 g x % 2 = x%2 := by unfold drop6; split <;> omega
  by_cases ho : x%2=1
  · unfold slot
    rw [Grid.slot_odd ho,Grid.slot_odd (show drop6 g x%2=1 by omega)]
    rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
    omega
  rw [forward_formula _ _ _ _ (by omega) (by omega) (by omega),
      forward_formula _ _ _ _ (by omega) (by omega) (by omega)]
  unfold drop6
  repeat' first | omega | split


theorem shrink_shape (sh : Grid.Shape m A h) (w : 134 ≤ A) :
    Grid.Shape (m-1) (A-6) (h-3) := by
  obtain ⟨_,l,u,a,b⟩ := sh
  constructor <;> omega

theorem same_len (sh : Grid.Shape m A h) : seamLen (m-1) (A-6) = seamLen m A := by
  have := sh.low
  have := sh.min
  unfold seamLen
  split <;> split <;> omega

set_option maxHeartbeats 1000000 in
theorem unspin_drop (gap : Gap A g) (sh : Grid.Shape m A h) {x : Nat}
    (_ok : keep g x) : unspin (m-1) (drop6 g x) = drop6 g (unspin m x) := by
  obtain ⟨l,r,step,w⟩ := gap
  have := sh.high
  unfold drop6 unspin
  repeat' first | omega | split

set_option maxHeartbeats 1000000 in
theorem perm_drop (gap : Gap A g) (sh : Grid.Shape m A h) {x : Nat}
    (ok : keep g x) : seamPerm (m-1) (A-6) (drop6 g x) = drop6 g (seamPerm m A x) := by
  obtain ⟨l,r,_,w⟩ := gap
  have sl := seamLen_le m A
  unfold keep at ok
  unfold seamPerm
  rw [same_len sh]
  simp only
  unfold drop6
  repeat' first | omega | split

theorem prior_reindex (gap : Gap A g) (sh : Grid.Shape m A h)
    {i : Nat} (hi : i ≤ 42*A+8) (pr : before A g (column A i) (42-i/A)) :
    prior (m-1) (A-6) (h-3) (reindex A g i) = drop6 g (prior m A h i) := by
  have w := gap.width
  have := sh.left
  have := gap.upper
  obtain ⟨d,c⟩ := place gap pr.keep
  have e : i<42*A ↔ reindex A g i < 42*(A-6) := by
    rw [← Nat.div_lt_iff_lt_mul (show 0<A by omega),
      ← Nat.div_lt_iff_lt_mul (show 0<A-6 by omega),d]
  by_cases hi' : i < 42*A
  · have u := (Nat.div_lt_iff_lt_mul (show 0<A by omega)).mpr hi'
    have x : column A i < A := by unfold column; omega
    obtain ⟨eq,hk⟩ := slot_back gap sh x (Nat.sub_le 42 (i/A)) pr
    have re (w' v : Nat) (hw : 42 ≤ w') (hv : v<42) : w'-42+v = w'-(42-v) := by omega
    unfold prior
    rw [ite_eq_left (e.mp hi'),ite_eq_left hi',d,
      re (h-3) _ (by omega) u,re h _ (by omega) u]
    unfold column at c eq hk
    rw [c,eq,unspin_drop gap sh hk]
  · have u : i/A=42 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have e1 := place_sum A i (by omega)
    have e2 := place_sum (A-6) (reindex A g i) (by omega)
    rw [u,Nat.mul_comm] at e1
    rw [d,u,Nat.mul_comm,c] at e2
    unfold prior
    rw [ite_eq_right (mt e.mpr hi'),ite_eq_right hi']
    unfold drop6 at *
    split at e2 <;> split <;> omega

theorem after_reindex (gap : Gap A g) (sh : Grid.Shape m A h)
    {j : Nat} (hj : j < 43*A) (pr : later A g (column A j) (j/A)) :
    after (m-1) (A-6) (h-3) (reindex A g j) = drop6 g (after m A h j) := by
  have w := gap.width
  obtain ⟨d,c⟩ := place gap pr.keep
  have u := (Nat.div_lt_iff_lt_mul (show 0<A by omega)).mpr hj
  have x : column A j < A := by unfold column; omega
  obtain ⟨eq,hk⟩ := slot_forward gap sh x (show j/A ≤ 42 by omega) pr
  unfold after
  unfold column at c eq hk
  rw [d,c,eq,perm_drop gap sh hk]

end IGrid.Local
