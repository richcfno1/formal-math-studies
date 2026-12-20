import Conflicts
open Finset
namespace OddGrids
noncomputable section

def picture (w h r s : ℤ) (f g : Field) :=
  (cut w h r).image (draw f) ∪ (cut w h s).image (reflect w ∘ draw g)

variable {w h r s H : ℤ} {f g : Field} {u v : Port} {p q : Point}
    {e d : Segment}

theorem unlike : (draw f p).1 ≠ (reflect w (draw g q)).1 ∧
    (draw f p).2 ≠ (reflect w (draw g q)).2 := by
  simp only [draw,reflect,mirrorPt,ne_eq,Prod.mk.injEq]
  omega

theorem pictureCount (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : r+s ≤ w) (hh : 0<h)
    (f g : Field) : ((picture w h r s f g).card : ℤ) = 2*w*h-(r+s) := by
  unfold picture
  rw [card_union_of_disjoint,card_image_of_injective,card_image_of_injective,
    Nat.cast_add, cutCount hr (by omega) hh, cutCount hs (by omega) hh]
  · ring
  · intro p q e
    exact targetDraw (unreflect.mp (congrArg Prod.snd e))
  · intro p q e
    exact targetDraw (congrArg Prod.snd e)
  · rw [disjoint_left]
    intro e h1 h2
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h1
    obtain ⟨q,hq,b⟩ := mem_image.mp h2
    exact (unlike (f:=f) (g:=g) (w:=w) (p:=p) (q:=q)).1 (congrArg Prod.fst b.symm)

theorem listed (he : e ∈ picture w h r s f g) :
    (∃ p ∈ cut w h r, draw f p=e) ∨ (∃ q ∈ cut w h s, reflect w (draw g q)=e) := by
  simpa only [picture,mem_union,mem_image,Function.comp_apply] using he

theorem pictureStep (W : Weave w H (normal r shut) (normal s shut) u v f g)
    (hh : h ≤ H) (he : e ∈ picture w h r s f g) : Diagonal w h e ∧ free e := by
  rcases listed he with ⟨p,p1,rfl⟩|⟨q,q1,rfl⟩
  · exact ⟨drawUnit W.red hh p1,freeDraw _ _⟩
  have z := drawUnit W.blue hh q1
  exact ⟨reflectUnit z, freeReflect (freeDraw _ _) z⟩

theorem endpoints (a : Diagonal w h e) (b : Diagonal w h d)
    (u : e.1=d.1 ∨ e.1=d.2 ∨ e.2=d.1 ∨ e.2=d.2) : e.1=d.1 ∨ e.2=d.2 := by
  have y := a.evenY
  have z := b.evenY
  rcases u with u|u|u|u
  · exact .inl u
  · have := congrArg Prod.snd u
    simp only [Diagonal] at *
    omega
  · have := congrArg Prod.snd u
    simp only [Diagonal] at *
    omega
  exact .inr u

theorem choose (W : Weave w H (normal r shut) (normal s shut) u v f g)
    (hh : h ≤ H) : Selection w h (picture w h r s f g) := by
  refine ⟨fun _ he => (pictureStep W hh he).1,?_,?_⟩
  · intro e he d hd i
    have z := endpoints (pictureStep W hh he).1 (pictureStep W hh hd).1 i
    rcases listed he with ⟨p,p1,rfl⟩|⟨p,p1,rfl⟩ <;>
      rcases listed hd with ⟨q,q1,rfl⟩|⟨q,q1,rfl⟩
    · have : p=q := z.elim (fun t => beforeInj W.red hh p1 q1 (sourceDraw t)) targetDraw
      rw [this]
    · exact (z.elim unlike.1 unlike.2).elim
    · exact (z.elim (Ne.symm unlike.1) (Ne.symm unlike.2)).elim
    · have : p=q := z.elim (fun t => beforeInj W.blue hh p1 q1 (sourceDraw (crossed.mp t)))
        (fun t => targetDraw (unreflect.mp t))
      rw [this]
  · intro e he d hd i
    rcases listed he with ⟨p,p1,rfl⟩|⟨p,p1,rfl⟩ <;>
      rcases listed hd with ⟨q,q1,rfl⟩|⟨q,q1,rfl⟩
    · rw [cellDraw i]
    · exact (disjointCells W hh p1 q1 i).elim
    · exact (disjointCells W hh q1 p1 i.symm).elim
    · rw [cellDraw (sameSquare (drawUnit W.blue hh p1) (drawUnit W.blue hh q1) i)]

end
end OddGrids
