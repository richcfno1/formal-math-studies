import Forced

namespace Avoid
namespace Lengths

variable {C : Lengths} {d : I} {x y : ℕ} {f g : ℕ → C.V}

def Feasible (C : Lengths) (d : I) (x y : ℕ) : Prop :=
  2*y+2 ≤ C.size ∧ ∃ a, d ≠ a ∧ 2*(x+C.l a)+2 ≤ C.size ∧
    (x+C.l a+2 ≤ y ∨ y+2 ≤ x+C.l a)

theorem feasible_plan (cut : x+y=C.l d) (le : x ≤ y) (h : C.Feasible d x y) :
    ∃ a b c, C.Plan d a b c x y := by
  obtain ⟨ends,a,ha,gap,dist⟩ := h
  obtain ⟨b,c,F⟩ := C.fill ha
  have := F.total
  exact ⟨a,b,c,⟨F,cut,le,dist,by omega,by omega⟩⟩

theorem split_dirs (hf : Circuit C.graph C.size (C.point d x) f)
    (hp : 0 < x) (hx : x < C.l d) :
    f 1 = C.point d (x-1) ∨ f 1 = C.point d (x+1) := by
  have := C.room d
  have e := hf.step 0 (by omega)
  rw [hf.first] at e
  exact neighbor hp hx e

theorem necessary_ordered (hp : 0 < x) (cut : x+y=C.l d) (le : x ≤ y)
    (hf : Circuit C.graph C.size (C.point d x) f)
    (hg : Circuit C.graph C.size (C.point d x) g)
    (av : Apart C.graph C.size f g)
    (l : f 1 = C.point d (x-1)) (r : g 1 = C.point d (x+1)) :
    C.Feasible d x y := by
  have hd := C.room d
  have hx : x < C.l d := by omega
  have l' : rev C.size g 1 = C.point d (x-1) := by
    rcases split_dirs hg.reverse hp hx with e|e
    · exact e
    · exact False.elim (reverse_other hg hp hx (e.trans r.symm))
  have r' : rev C.size f 1 = C.point d (x+1) := by
    rcases split_dirs hf.reverse hp hx with e|e
    · exact False.elim (reverse_other hf hp hx (e.trans l.symm))
    · exact e
  have rg := follow_right hg hx.le r
  have rf := follow_right hf.reverse hx.le r'
  have mid := midpoint hf av (by omega)
  have mid' := midpoint hg av.flip (by omega)
  constructor
  · by_contra! bad
    have hk : C.size/2 ≤ C.l d-x := by omega
    exact mid' ((rg _ hk).trans (rf _ hk).symm)
  obtain ⟨a,da,ta⟩ := enter hf hp hx l
  obtain ⟨b,db,tb⟩ := enter hg.reverse hp hx l'
  have far : g y = .inl true := by rw [rg _ (by omega),cut,C.right]
  have far' : rev C.size f y = .inl true := by rw [rf _ (by omega),cut,C.right]
  have ea : f (x+C.l a) = g y := by rw [ta _ le_rfl,C.right,far]
  have eb : rev C.size g (x+C.l b) = rev C.size f y := by rw [tb _ le_rfl,C.right,far']
  have ma := C.room_two da
  have mb := C.room_two db
  have qa := delay hg av (by omega) (by omega) ea
  have qb := delay hf.reverse av.reverse.flip (by omega) (by omega) eb
  by_cases u : 2*(x+C.l a)+2 ≤ C.size
  · exact ⟨a,da,u,qa⟩
  by_cases w : 2*(x+C.l b)+2 ≤ C.size
  · exact ⟨b,db,w,qb⟩
  by_cases same : a=b
  · subst b
    let k := C.size/2-x
    have hk : k ≤ C.l a := by unfold k; omega
    have eq := (ta k hk).trans (tb k hk).symm
    rw [show x+k=C.size/2 by unfold k; omega] at eq
    exact False.elim (mid eq)
  obtain ⟨p,c,F⟩ := C.fill da
  have h := F.total
  have h1 := C.ok p
  have h2 := C.ok c
  rcases F.complete b with e|e|e|e <;> subst b <;> first | contradiction | omega

theorem interior_iff (hp : 0 < x) (cut : x+y=C.l d) (le : x ≤ y) :
    (∃ f g, Circuit C.graph C.size (C.point d x) f ∧
      Circuit C.graph C.size (C.point d x) g ∧ Apart C.graph C.size f g) ↔
    C.Feasible d x y := by
  constructor
  · rintro ⟨f,g,hf,hg,av⟩
    have := C.room d
    have ne := (av 1 (by decide) (by omega)).1
    rcases split_dirs hf hp (by omega) with p|p <;> rcases split_dirs hg hp (by omega) with q|q
    · exact False.elim (ne (p.trans q.symm))
    · exact necessary_ordered hp cut le hf hg av p q
    · exact necessary_ordered hp cut le hg hf av.flip q p
    · exact False.elim (ne (p.trans q.symm))
  · intro h
    obtain ⟨a,b,c,p⟩ := feasible_plan cut le h
    exact launch p false

end Lengths
end Avoid
