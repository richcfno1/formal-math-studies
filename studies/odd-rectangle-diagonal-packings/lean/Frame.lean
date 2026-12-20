import Tiles
namespace OddGrids

def next (a : Mask) : Mask := fun t => a (t+1)

def surround (w h r : ℤ) (a c : Mask) (f : Field) : Field := fun x y =>
  if x=0 ∧ y=h-1 then ⟨True,False,True⟩ else
  if x=0 then ⟨True,y<r ∧ a y,y+1<r ∧ a (y+1)⟩ else
  if y=h-1 then ⟨True,¬(w-x<r ∧ ¬c (w-x)),¬(w-1-x<r ∧ ¬c (w-1-x))⟩ else
  f (x-1) y

def extend (w h : ℤ) (z : Mask) (g : Field) : Field := fun x y =>
  if x=w-1 then ⟨False,False,False⟩ else
  if y=h-1 then ⟨z (w-2-x),False,False⟩ else g x y

def advance (z : Mask) : Mask := fun i => 0 < i ∧ z (i-1)

variable {w h r s : ℤ} {a b c z : Mask} {f g : Field}

theorem frameRed (hr : 0 < r) (hw : r<w) (hh : r<h)
    (e : Lines (w-1) (h-1) f (normal (r-1) (next a)) (normal (r-1) (next c))) :
    Lines w h (surround w h r a c f) (normal r a) (normal r c) := by
  constructor
  · intro x y hx hX hy hY
    by_cases ey : y=h-1
    · simp only [surround, Node.hi,Node.ho]; split_ifs <;> grind
    by_cases ex : x=0
    · have u := e.left y hy (by omega)
      simp only [normal,next] at u
      simp [surround,ex,ey,Node.hi]
      grind
    simpa [surround,ey,ex,show x+1≠0 by omega] using e.row (x-1) y (by omega) (by omega) hy (by omega)
  · intro x y hx hX hy hY
    by_cases ex : x=0
    · simp only [surround,Node.up,Node.dn]; split_ifs <;> grind
    by_cases ey : y+1=h-1
    · have u := e.top (x-1) (by omega) (by omega)
      simp only [normal,next] at u
      simp [surround,ex,ey,show y≠h-1 by omega,Node.dn]
      grind
    simpa [surround,ex,ey,show y≠h-1 by omega] using e.col (x-1) y (by omega) (by omega) hy (by omega)
  · intro y hy hY
    simp only [surround,normal,Node.ho]; split_ifs <;> grind
  · intro x hx hX
    by_cases ex : x=0
    · simp [surround,ex,show 0≠h-1 by omega,Node.dn,normal,hr]
    have u := e.bottom (x-1) (by omega) (by omega)
    simp [surround,ex,show 0≠h-1 by omega,normal,next] at u ⊢
    grind
  · intro y hy hY
    by_cases ey : y=h-1
    · simp [surround,ey,show w-1≠0 by omega,Node.hi,normal,hr]
    have u := e.right y hy (by omega)
    simp [surround,ey,show w-1≠0 by omega,normal,next] at u ⊢
    grind
  · intro x hx hX
    simp only [surround,normal,Node.up]; split_ifs <;> grind


theorem frameBlue (hw : s<w) (hh : s<h) (hs : 0<s)
    (e : Lines (w-1) (h-1) g (normal s b) (loose z)) :
    Lines w h (extend w h z g) (normal s b) (loose (advance z)) := by
  constructor
  · intro x y hx hX hy hY
    by_cases ey : y=h-1
    · simp only [extend,Node.hi,Node.ho]; split_ifs <;> grind
    by_cases ex : x+1=w-1
    · have u := e.right y hy (by omega)
      simp only [loose,shut] at u
      simp [extend,ex,ey,show x≠w-1 by omega,Node.ho]
      grind
    simpa [extend,ey,ex,show x≠w-1 by omega] using e.row x y hx (by omega) hy (by omega)
  · intro x y hx hX hy hY
    by_cases ex : x=w-1
    · simp [extend,ex,Node.up,Node.dn]
    by_cases ey : y+1=h-1
    · have u := e.top x hx (by omega)
      simp only [loose] at u
      simp [extend,ey,ex,show y≠h-1 by omega,Node.dn]
      grind
    simpa [extend,ex,ey,show y≠h-1 by omega] using e.col x y hx (by omega) hy (by omega)
  · intro y hy hY
    by_cases ey : y=h-1
    · simp [extend,ey,Node.ho,normal,show 0≠w-1 by omega]; omega
    simpa [extend,ey,show 0≠w-1 by omega] using e.left y hy (by omega)
  · intro x hx hX
    by_cases ex : x=w-1
    · simp [extend,ex,Node.dn,normal]; omega
    simpa [extend,ex,show 0≠h-1 by omega] using e.bottom x hx (by omega)
  · simp [extend,Node.hi,loose,shut]
  · intro x hx hX
    simp only [extend,loose,advance,Node.up]; split_ifs <;> grind

theorem frameLegal
    (hz : Stops z (w-1-r))
    (e : Weave (w-1) (h-1) (normal (r-1) (next a)) (normal s b)
      (normal (r-1) (next c)) (loose z) f g) :
    ∀ x y, 0 ≤ x → x<w → 0 ≤ y → y<h →
      Legal (surround w h r a c f x y) (extend w h z g (w-1-x) y) := by
  intro x y hx hX hy hY
  by_cases ex : x=0
  · simp only [surround, extend, Legal,Node.hi,Node.ho,Node.dn,Node.up]; split_ifs <;> grind
  by_cases ey : y=h-1
  · have := hz (w-2-(w-1-x))
    simp [surround,extend,ex,ey,show w-1-x ≠ w-1 by omega, Legal,Node.hi,Node.ho,Node.dn,Node.up]
    grind
  have u := e.valid (x-1) y (by omega) (by omega) hy (by omega)
  rw [show w-1-1-(x-1) = w-1-x by omega] at u
  simpa [surround,extend,ex,ey,show w-1-x ≠ w-1 by omega] using u


theorem frame {k l : ℤ} (hr : 0<r) (hs : 0<s) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hd : r*s-k*l < k+s) (prev : Possible (r-1) s k l) : Possible r s k l := by
  intro a b c
  obtain ⟨z,hz,u⟩ := prev (next a) b (next c)
  rw [show r-1+s+k = r+s+k-1 by omega, show r-1+s+l=r+s+l-1 by omega] at u
  rw [sub_mul,one_mul] at hz
  obtain ⟨f,g,v⟩ := u
  refine ⟨advance z,?_,surround (r+s+k) (r+s+l) r a c f,extend (r+s+k) (r+s+l) z g,
      frameRed hr (by omega) (by omega) v.red,frameBlue (by omega) (by omega) hs v.blue,
      frameLegal ?_ v⟩
  · intro i hi h
    exact hz _ (by omega) h.2
  · intro i hi; exact hz i (by omega)

end OddGrids
