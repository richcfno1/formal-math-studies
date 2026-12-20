import Band
namespace OddGrids

variable {r s k l : ℤ} {a b c : Mask} {f g : Field} {u v d : Port}

theorem redLines (hr : k ≤ r) (hs : 0 < s) (hk : 0 < k) (hl : s ≤ l)
    (ins : ∀ i, u.side i ↔ i<r-k ∧ c (k+i))
    (outs : ∀ i, v.side i ↔ i<r ∧ c i)
    (oc : ∀ i, v.cap i ↔ if i<k then ¬c i else u.cap (i-k))
    (e : Lines (r+s) (r+l-k) f (normal (r-k) (rise r (s+k) a)) u) :
    Lines (r+s+k) (r+s+l) (joinR r s k l a c f) (normal r a) v := by
  constructor
  · intro x y hx hX hy hY
    by_cases eq : s+k ≤ y
    · by_cases ez : x+1<r+s
      · simpa only [joinR,ite_eq_left (show x<r+s ∧ s+k ≤ y by omega),
          ite_eq_left (And.intro ez eq)] using e.row x (y-(s+k)) hx ez (by omega) (by omega)
      by_cases ex : x<r+s
      · have u' := e.right (y-(s+k)) (by omega) (by omega)
        rw [ins,show r+s-1=x by omega] at u'
        simp only [joinR,ite_eq_left (And.intro ex eq),
          ite_eq_right (show ¬(x+1<r+s ∧ s+k ≤ y) by omega)]
        grind [redBand,rm,Node.ho]
      simpa only [joinR,ite_eq_right (show ¬(x<r+s ∧ s+k ≤ y) by grind),
        ite_eq_right (show ¬(x+1<r+s ∧ s+k ≤ y) by grind)]
        using bandRowR (a:=a) (c:=c) hr hs hk hl x y hx hX hy hY
    simpa only [joinR,ite_eq_right (show ¬(x<r+s ∧ s+k ≤ y) by grind),
      ite_eq_right (show ¬(x+1<r+s ∧ s+k ≤ y) by grind)]
      using bandRowR (a:=a) (c:=c) hr hs hk hl x y hx hX hy hY
  · intro x y hx hX hy hY
    by_cases ex : x<r+s
    · by_cases ey : s+k ≤ y
      · simpa [joinR,ex,ey,show s+k ≤ y+1 by omega,show y+1-(s+k)=y-(s+k)+1 by omega]
          using e.col x (y-(s+k)) hx ex (by omega) (by omega)
      by_cases ez : s+k ≤ y+1
      · have u' := e.bottom x hx ex
        simp only [normal,rise] at u'
        simp [joinR,ex,ey,ez,show y+1-(s+k)=0 by omega]
        rw [u']
        simp only [redBand,Node.up,rm,show x+y+1=x+(s+k) by omega]
        clear u' oc ins outs
        grind
      simpa only [joinR,ite_eq_right (show ¬(x<r+s ∧ s+k ≤ y) by grind),
        ite_eq_right (show ¬(x<r+s ∧ s+k ≤ y+1) by grind)]
        using bandColR (a:=a) (c:=c) hr hs hk hl x y hx hX hy hY
    simpa only [joinR,ite_eq_right (show ¬(x<r+s ∧ s+k ≤ y) by grind),
      ite_eq_right (show ¬(x<r+s ∧ s+k ≤ y+1) by grind)]
      using bandColR (a:=a) (c:=c) hr hs hk hl x y hx hX hy hY
  · intro y hy hY
    by_cases ey : s+k ≤ y
    · have z := e.left (y-(s+k)) (by omega) (by omega)
      simp only [normal,rise] at z
      simp [joinR,ey,show 0<r+s by omega,normal]
      grind
    simp [joinR,ey,redBand,Node.ho,rm,normal]
    grind
  · intro x hx hX
    simp [joinR,show ¬s+k ≤ 0 by omega,redBand,Node.dn,rm,normal]
    grind
  · intro y hy hY
    simp [joinR,show ¬r+s+k-1<r+s by omega,redBand,Node.hi,rm,outs]
    grind
  · intro x hx hX
    rw [oc]
    by_cases ex : x<r+s
    · have z := e.top x hx ex
      simp [joinR,ex,show s+k ≤ r+s+l-1 by omega, show r+s+l-1-(s+k)=r+l-k-1 by omega]
      grind
    simp [joinR,ex,redBand,Node.up,rm]
    grind


theorem blueLines (hr : k ≤ r) (hs : 0 < s) (hk : 0 < k) (hl : s ≤ l)
    (ds : Stops d.side (r+l-k)) (dc : Stops d.cap (r+s))
    (e : Lines (r+s) (r+l-k) g (normal s shut) d) :
    Lines (r+s+k) (r+s+l) (joinB s k b g) (normal s b) d := by
  constructor
  · intro x y hx hX hy hY
    by_cases ey : s+k ≤ y
    · by_cases ex : k ≤ x
      · simpa [joinB,ex,ey,show k ≤ x+1 by omega,show x+1-k=x-k+1 by omega]
          using e.row (x-k) (y-(s+k)) (by omega) (by omega) (by omega) (by omega)
      by_cases ez : k ≤ x+1
      · have u := e.left (y-(s+k)) (by omega) (by omega)
        simp only [normal,shut] at u
        simp [joinB,ex,ez,ey,show x+1-k=0 by omega,blueBand,Node.hi,bm]
        grind
      simpa [joinB,ex,ez] using bandRowB (b:=b) hs hk x y hx hy
    simpa [joinB,ey] using bandRowB (b:=b) hs hk x y hx hy
  · intro x y hx hX hy hY
    by_cases ex : k ≤ x
    · by_cases ey : s+k ≤ y
      · simpa [joinB,ex,ey,show s+k ≤ y+1 by omega,show y+1-(s+k)=y-(s+k)+1 by omega]
          using e.col (x-k) (y-(s+k)) (by omega) (by omega) (by omega) (by omega)
      by_cases ez : s+k ≤ y+1
      · have u := e.bottom (x-k) (by omega) (by omega)
        simp only [normal,shut] at u
        simp [joinB,ex,ez,ey,show y+1-(s+k)=0 by omega,blueBand,Node.up,bm]
        grind
      simpa [joinB,ey,ez] using bandColB (b:=b) hs hk x y hx hy
    simpa [joinB,ex] using bandColB (b:=b) hs hk x y hx hy
  · intro y hy hY
    simp [joinB,show ¬k ≤ 0 by omega,blueBand,Node.ho,bm,normal]
    grind
  · intro x hx hX
    simp [joinB,show ¬s+k ≤ 0 by omega,blueBand,Node.dn,bm,normal]
    grind
  · intro y hy hY
    by_cases ey : s+k ≤ y
    · have u := e.right (y-(s+k)) (by omega) (by omega)
      simp [joinB,ey,show k ≤ r+s+k-1 by omega,show r+s+k-1-k=r+s-1 by omega]
      grind
    simp [joinB,ey,blueBand,Node.hi,bm,ds _ (show r+l-k ≤ r+s+l-1-y by omega)]
    grind
  · intro x hx hX
    by_cases ex : k ≤ x
    · have u := e.top (x-k) (by omega) (by omega)
      simp [joinB,ex,show s+k ≤ r+s+l-1 by omega,show r+s+l-1-(s+k)=r+l-k-1 by omega]
      grind
    simp [joinB,ex,blueBand,Node.up,bm,dc _ (show r+s ≤ r+s+k-1-x by omega)]
    grind

theorem glue (hr : k ≤ r) (hs : 0 < s) (hk : 0 < k) (hl : s ≤ l)
    (ins : ∀ i, u.side i ↔ i<r-k ∧ c (k+i))
    (outs : ∀ i, v.side i ↔ i<r ∧ c i)
    (oc : ∀ i, v.cap i ↔ if i<k then ¬c i else u.cap (i-k))
    (ds : Stops d.side (r+l-k)) (dc : Stops d.cap (r+s))
    (e : Can (r+s) (r+l-k) (normal (r-k) (rise r (s+k) a)) (normal s shut) u d) :
    Can (r+s+k) (r+s+l) (normal r a) (normal s b) v d := by
  obtain ⟨f,g,o⟩ := e
  refine ⟨joinR r s k l a c f,joinB s k b g,
    redLines hr hs hk hl ins outs oc o.red,blueLines hr hs hk hl ds dc o.blue,?_⟩
  intro x y hx hX hy hY
  by_cases ex : x<r+s ∧ s+k ≤ y
  · simpa only [joinR,joinB,ite_eq_left ex,
      ite_eq_left (show k ≤ r+s+k-1-x ∧ s+k ≤ y by omega),
      show r+s+k-1-x-k=r+s-1-x by omega]
      using o.valid x (y-(s+k)) hx ex.1 (by omega) (by omega)
  simpa only [joinR,joinB,ite_eq_right ex,
    ite_eq_right (show ¬(k ≤ r+s+k-1-x ∧ s+k ≤ y) by omega)]
    using bandLegal (a:=a) (b:=b) (c:=c) hr hs hk hl x y hx hX hy hY ex

end OddGrids
