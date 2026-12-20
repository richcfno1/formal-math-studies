import Geometry
open Finset
namespace OddGrids

theorem allOrders {w h : ℤ} (hw : 0 < w) (hh : 0 < h) :
    D (2*w-1) (2*h-1) (T (min w h) (max w h)) := by
  rcases le_total w h with a|a
  · rw [min_eq_left a,max_eq_right a]
    have u := oddRectangles hw a
    simpa only [D,identical,Maximum] using u
  rw [min_eq_right a,max_eq_left a]
  have low := optimum hh a
  have cap (p : ℤ) (_hp : 0 ≤ p) (pu : p ≤ h) (f : Fits w h p) :
      2*w*h-p ≤ T h w := by
    have m : h-p ≤ bonus h w := by
      apply (bonus_iff hh a (by omega)).mpr
      rw [show h-(h-p)=p by omega]
      unfold Fits at *
      nlinarith
    unfold T
    linarith
  constructor
  · intro S e
    have q := (identical w h S).mp e
    obtain ⟨p,hp,hm,hf,x⟩ := areaBound hw hh q
    exact x.trans (cap p hp (by omega) hf)
  · obtain ⟨_,S,b,c⟩ := low
    obtain ⟨p,hp,hm,hf,x⟩ := areaBound hh hw b.1
    have q : Fits w h p := by unfold Fits at *; nlinarith
    obtain ⟨A,u,j⟩ := construct hw hh hp (by omega) (by omega) q
    have br := cap p hp (by omega) q
    exact ⟨A,(identical w h A).mpr u.1,by linarith⟩

theorem allOdd (W H : ℤ) (hw : 0<W) (hh : 0<H) (ow : W%2=1) (oh : H%2=1) :
    D W H (T ((min W H+1)/2) ((max W H+1)/2)) := by
  have q := allOrders (w:=(W+1)/2) (h:=(H+1)/2) (by omega) (by omega)
  rw [show 2*((W+1)/2)-1=W by omega,show 2*((H+1)/2)-1=H by omega,
    show min ((W+1)/2) ((H+1)/2)=(min W H+1)/2 by omega,
    show max ((W+1)/2) ((H+1)/2)=(max W H+1)/2 by omega] at q
  exact q

end OddGrids
