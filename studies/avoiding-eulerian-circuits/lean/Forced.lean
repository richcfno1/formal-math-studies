import Mirror

namespace Avoid
namespace Lengths
variable {C : Lengths} {d : I} {x : ℕ} {g : ℕ → C.V} {v : C.V}

theorem neighbor (hx : 0 < x) (hu : x < C.l d) (hv : C.graph.Adj (C.point d x) v) :
    v = C.point d (x-1) ∨ v = C.point d (x+1) := by
  obtain ⟨⟨j,t,ht⟩,he⟩ := hv
  change Same (C.point d x,v) (C.point j t,C.point j (t+1)) at he
  rcases (ordered _ _ _ _).mp he with ⟨eq,h⟩|⟨eq,h⟩
  · obtain ⟨rfl,rfl⟩ | impossible := point_eq hu.le ht.le eq
    · exact Or.inr h
    · omega
  · obtain ⟨rfl,e⟩|impossible := point_eq hu.le ht eq
    · left; rw [show x-1=t by omega]; exact h
    · omega

theorem first_step (h : C.graph.Adj (.inl false) v) :
    ∃ a, v = C.point a 1 := by
  obtain ⟨⟨a,t,ht⟩,he⟩ := h
  change Same (.inl false,v) (C.point a t,C.point a (t+1)) at he
  rw [← C.left a] at he
  have ha := C.ok a
  rcases (ordered _ _ _ _).mp he with ⟨e,rfl⟩|⟨e,rfl⟩
  · have := point_eq (by omega) ht.le e
    exact ⟨a,by rw [show t=0 by omega]⟩
  · have := point_eq (by omega) ht e
    omega

theorem follow_left (hg : Circuit C.graph C.size (C.point d x) g)
    (hx : x ≤ C.l d) (s : g 1 = C.point d (x-1)) :
    ∀ t ≤ x, g t = C.point d (x-t) := by
  intro t ht
  have := C.room d
  apply progress hg (fun i => C.point d (x-i)) (by omega)
    (by simpa using hg.first) s
  intro i pos lt w hw
  rcases neighbor (d := d) (x := x-i) (by omega) (by omega) hw with h|h
  · right; rw [h,show x-i-1=x-(i+1) by omega]
  · left; rw [h,show x-i+1=x-(i-1) by omega]

theorem follow_right (hg : Circuit C.graph C.size (C.point d x) g)
    (hx : x ≤ C.l d) (s : g 1 = C.point d (x+1)) :
    ∀ t ≤ C.l d-x, g t = C.point d (x+t) := by
  intro t ht
  have := C.room d
  apply progress hg (fun i => C.point d (x+i)) (by omega) hg.first s
  intro i pos lt w hw
  rcases neighbor (d := d) (x := x+i) (by omega) (by omega) hw with h|h
  · left; rw [h,show x+i-1=x+(i-1) by omega]
  · right; exact h

theorem continue_on {a : I} {k : ℕ} (hg : Circuit C.graph C.size v g)
    (hs : k+C.l a ≤ C.size) (h0 : g k = .inl false) (h1 : g (k+1) = C.point a 1) :
    ∀ t ≤ C.l a, g (k+t) = C.point a t := by
  intro t
  induction t using Nat.twoStepInduction with
  | zero => exact fun _ => h0.trans (C.left _).symm
  | one => exact fun _ => h1
  | more i hprev hcurr =>
    intro ht
    have u := hprev (by omega)
    have w := hcurr (by omega)
    have hs := hg.step (k+(i+1)) (by omega)
    rw [w] at hs
    rcases neighbor (d := a) (x := i+1) (by omega) (by omega) hs with bad|good
    · have no := hg.no_return (i := k+i) (by omega)
      rw [show k+(i+1)+1=k+i+2 by omega,show i+1-1=i by omega] at bad
      exact False.elim (no (u.trans bad.symm))
    · simpa [Nat.add_assoc] using good

theorem enter (hg : Circuit C.graph C.size (C.point d x) g)
    (hp : 0 < x) (hx : x < C.l d) (s : g 1 = C.point d (x-1)) :
    ∃ a, d ≠ a ∧ ∀ t ≤ C.l a, g (x+t) = C.point a t := by
  have := C.room d
  have lefts := follow_left hg hx.le s
  have eq : g x = .inl false := by simpa [left] using lefts x le_rfl
  have adj := hg.step x (by omega)
  rw [eq] at adj
  obtain ⟨a,ha⟩ := first_step adj
  have ne : d ≠ a := by
    intro e
    subst a
    have bad := hg.no_return (i := x-1) (by omega)
    rw [lefts _ (by omega),show x-(x-1)=1 by omega,show x-1+2=x+1 by omega,ha] at bad
    exact bad rfl
  have := C.room_two ne
  exact ⟨a,ne,continue_on hg (by omega) eq ha⟩

theorem reverse_other (hg : Circuit C.graph C.size (C.point d x) g)
    (hp : 0 < x) (hx : x < C.l d) : rev C.size g 1 ≠ g 1 := by
  intro e
  have := C.room d
  obtain ⟨a,ha⟩ := hg.step 0 (by omega)
  have hlast : Uses C.graph g a (C.size-1) := by
    unfold rev at e
    unfold Uses
    rw [show C.size-1+1=C.size by omega,hg.last,← hg.first,e]
    exact same_link (Or.inr rfl) ha
  have := (hg.once a).unique (y₁ := 0) ⟨by omega,ha⟩ ⟨by omega,hlast⟩
  omega

end Lengths
end Avoid
