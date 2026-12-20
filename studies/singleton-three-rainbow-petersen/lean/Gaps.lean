import Slopes

namespace Singleton

variable {s t : Bool} {i j e b : ℤ} {c f m : Col}

theorem oneGap (d : Direction e) (h : Direction b)
    (w : outside (tile s (i-e)).x (tile s i) c.x)
    (y : outside (tile t (j-b)).x (tile t j) c.x)
    (a : total c.x ≤ 5)
    (o : outside (tile s i).x c (tile t j).x) :
    t=s ∧ j%6=(i+2*e)%6 ∧ b= -e := by
  obtain ⟨rfl,l⟩ := strongStrong (extension d w) (extension h y) a
  have H : b= -e := by
    by_contra n
    exact differing o (by omega) (congrArg Col.x (sameTile (by unfold Direction at *; omega)))
  exact ⟨rfl,by omega,H⟩

theorem twoGap (d : Direction e) (h : Direction b)
    (w : outside (tile s (i-e)).x (tile s i) c.x)
    (y : outside (tile t (j-b)).x (tile t j) f.x)
    (a : cost c=7) (g : cost f=7)
    (o : inside c) (p : inside f)
    (z : outside (tile s i).x c f.x) (l : outside (tile t j).x f c.x) :
    t=s ∧ j%6=(i+3*e)%6 ∧ b= -e := by
  have x := extension d w
  have X := extension h y
  have c1 := twoHits d a.le x o (v:=f.x) (by rwa [add_sub_cancel_right])
  have f1 := twoHits h g.le X p (v:=c.x) (by rwa [add_sub_cancel_right])
  have C := inside_bound o
  have F := inside_bound p
  unfold cost at a g
  obtain ⟨rfl,q⟩ := strongWeak x f1 (by omega)
  obtain ⟨_,r⟩ := strongWeak X c1 (by omega)
  unfold Direction at *
  exact ⟨rfl,by omega,by omega⟩

theorem threeGap (d : Direction e) (h : Direction b)
    (w : outside (tile s (i-e)).x (tile s i) c.x)
    (y : outside (tile t (j-b)).x (tile t j) f.x)
    (a : cost c=7) (g : cost f=7) (r : cost m=6)
    (o : inside c) (p : inside f) (u : inside m)
    (z : outside (tile s i).x c m.x) (l : outside (tile t j).x f m.x)
    (v : outside c.x m f.x) :
    t=s ∧ j%6=(i+4*e)%6 ∧ b= -e := by
  have x := extension d w
  have X := extension h y
  have c1 := twoHits d a.le x o (v:=m.x) (by rwa [add_sub_cancel_right])
  have f1 := twoHits h g.le X p (v:=m.x) (by rwa [add_sub_cancel_right])
  obtain ⟨rfl,q,Z⟩ := weakWeak u r c1 f1
  have m1 := weakDifferent d h (s:=s) (i:=i+e+e) (u:=c.x) (v:=f.x)
    (by rwa [add_sub_cancel_right]) (by rw [sameTile (j:=j+b) (by omega)]; exact X) Z v
  exact ⟨rfl,by omega,m1⟩

end Singleton
