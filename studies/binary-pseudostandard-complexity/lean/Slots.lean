import Closures
namespace SixN
open scoped Classical

/-- A prefix of length j contributes the code j+2. Codes 1 and 0
represent a single central letter and an empty overlap, respectively. -/
def Fits (u : Stream) (e f : Bool) (r : Nat) :=
  r=0 ∨ (r=1 ∧ e=false) ∨
    ∃ j, r=j+2 ∧ Mirror u j e ∧ (u j ^^ e)=f

noncomputable def slot (u : Stream) (m : Nat) (e f : Bool) :=
  Nat.findGreatest (Fits u e f) (m+1)

variable {u : Stream} {m p j r : Nat} {e f t : Bool}

theorem spec (u : Stream) (m : Nat) (e f : Bool) : Fits u e f (slot u m e f) :=
  Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl)

theorem limit (u : Stream) (m : Nat) (e f : Bool) : slot u m e f ≤ m+1 :=
  Nat.findGreatest_le _

theorem Fits.le (h : Fits u e f r) (a : r≤m+1) : r≤slot u m e f :=
  Nat.le_findGreatest a h

theorem at_least (u : Stream) (m : Nat) (f : Bool) : 1≤slot u m false f :=
  Fits.le (Or.inr (Or.inl ⟨rfl,rfl⟩)) (by omega)

theorem slot_empty (u : Stream) (hm : 0<m) (e : Bool) :
    2≤slot u m e (u 0 ^^ e) :=
  Fits.le (Or.inr (Or.inr ⟨0,rfl,fun _ _ h => by omega,rfl⟩)) (by omega)

theorem Mirror.enter (b : Mirror u m e) (h : m<p) :
    m+2≤slot u p e (u m ^^ e) :=
  Fits.le (Or.inr (Or.inr ⟨m,rfl,b,rfl⟩)) (by omega)

theorem Next.replace (a : Next u m p) (b : Mirror u m e) :
    slot u p e (u m ^^ e)=m+2 := by
  have g := b.enter a.1
  have l := limit u p e (u m ^^ e)
  rcases spec u p e (u m ^^ e) with z|⟨z,_⟩|⟨i,z,h,_⟩
  · omega
  · omega
  by_contra fail
  exact a.2.2.2 i (by omega) (by omega) ⟨e,h⟩

theorem Next.keep (a : Next u m p) (b : Mirror u m e) (hm : 0<m)
    (d : t≠e ∨ f≠(u m ^^ e)) : slot u p t f=slot u m t f := by
  have := a.1
  have h₁ := limit u m t f
  have h₂ := limit u p t f
  have x := (spec u m t f).le (m:=p) (by omega)
  suffices w : slot u p t f≤m+1 from Nat.le_antisymm ((spec u p t f).le w) x
  rcases spec u p t f with z|⟨z,_⟩|⟨i,z,h,v⟩
  · omega
  · omega
  by_contra fail
  have eq : i=m := by
    by_contra ne
    exact a.2.2.2 i (by omega) (by omega) ⟨t,h⟩
  subst i
  have r := h.unique b hm
  subst t
  exact d.elim (fun e => e rfl) (fun e => e v.symm)

theorem next_before (pal : Pal u p) (hp : 1<p) :
    ∃ m, 0<m ∧ Next u m p := by
  let m := Nat.findGreatest (Pal u) (p-1)
  have onep : Pal u 1 := ⟨false,one u⟩
  have pos : 1≤m := Nat.le_findGreatest (by omega) onep
  have top : m≤p-1 := Nat.findGreatest_le _
  exact ⟨m,pos,by omega,Nat.findGreatest_spec (by omega : 1≤p-1) onep,pal,
    fun _ i j => Nat.findGreatest_is_greatest i (by omega)⟩

theorem cut (g : Generalized u) (hp : 1<p) :
    ∃ m q, 0<m ∧ m<p ∧ p≤q ∧ Next u m q := by
  have ex := g.long p
  obtain ⟨b,y⟩ := Nat.find_spec ex
  obtain ⟨m,d,a⟩ := next_before y (by omega)
  refine ⟨m, Nat.find ex,d,?_,b,a⟩
  exact Nat.lt_of_not_ge (fun t => Nat.find_min ex a.1 ⟨t,a.2.1⟩)

end SixN
