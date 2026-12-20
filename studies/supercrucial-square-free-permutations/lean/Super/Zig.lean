import Super.Basic

namespace Super
variable {w q : Seq} {n i j t s p r : Nat}

theorem flip2 {a b c : Bool} (h : a ≠ b) (g : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem Zig.period (h : Zig w n) (hu : i+4*t+1 < n) : up w i = up w (i+4*t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have a := h (i+4*t) (by omega)
    have b := h (i+4*t+2) (by omega)
    rw [show i+4*(t+1) = i+4*t+2+2 by omega]
    exact (ih (by omega)).trans (flip2 a b)

theorem Zig.width (h : Zig w n) (hp : 2 ≤ p) (hl : s+2*p ≤ n) (g : Sq w s p) :
    p%4 = 0 := by
  have a : up w s = up w (s+p) := by
    simpa [up] using g 0 1 (by omega) (by omega)
  by_cases h2 : p=2
  · subst p; exact (h _ (by omega) a).elim
  have b : up w (s+1) = up w (s+p+1) := by
    simpa [up] using g 1 2 (by omega) (by omega)
  let d := p/4
  have rem : p=4*d ∨ p=4*d+1 ∨ p=4*d+2 ∨ p=4*d+3 := by unfold d; omega
  rcases rem with e | e | e | e
  · omega
  · have x := h.period (i:=s+1) (t:=d) (by omega)
    have y := h.period (i:=s+2) (t:=d) (by omega)
    rw [show s+1+4*d = s+p by omega] at x
    rw [show s+2+4*d = s+p+1 by omega] at y
    exact (h s (by omega) (a.trans (x.symm.trans (b.trans y.symm)))).elim
  · have x := h.period (i:=s+2) (t:=d) (by omega)
    rw [show s+2+4*d = s+p by omega] at x
    exact (h s (by omega) (a.trans x.symm)).elim
  · have x := h.period (i:=s) (t:=d+1) (by omega)
    have y := h.period (i:=s+1) (t:=d) (by omega)
    rw [show s+4*(d+1) = s+p+1 by omega] at x
    have g' := h (s+1+4*d) (by omega)
    rw [show s+1+4*d+2=s+p by omega] at g'
    exact (g' (y.symm.trans (b.trans (x.symm.trans a)))).elim

theorem interior (h : Zig w n) (e : Extension w q n r)
    (lo : 3 ≤ r) (hi : r+3 ≤ n) : ¬Free q (n+1) := by
  intro f
  have g := f.zig e.1
  have left (i : Nat) (hl : i+1<r) : up w i = up q i := by
    simpa [cmp,up,shift,hl,show i<r by omega] using e.2 i (i+1) (by omega) (by omega)
  have right (i : Nat) (hl : r ≤ i) (hu : i+1<n) : up w i = up q (i+1) := by
    simpa [cmp,up,shift,show ¬ i<r by omega,show ¬i+1<r by omega] using
      e.2 i (i+1) (by omega) hu
  have a := h.period (i:=r-3) (t:=1) (by omega)
  have b := g.period (i:=r-3) (t:=1) (by omega)
  have c := g.period (i:=r-2) (t:=1) (by omega)
  rw [show r-3+4*1=r+1 by omega] at a b
  rw [show r-2+4*1=r+1+1 by omega] at c
  rw [← left _ (by omega), ← right r (by omega) (by omega)] at b
  rw [← left _ (by omega), ← right (r+1) (by omega) (by omega)] at c
  have z := h (r-2) (by omega)
  rw [show r-2+2=r by omega] at z
  exact z (c.trans (a.symm.trans b))

/-- A square-free subsequence in one parity suffices once the local inequalities alternate. -/
theorem layer {v : Seq} {m : Nat} (zig : Zig w n) (free : Free v m)
    (r : Nat) (rr : r ≤ 1) (len : n ≤ 2*m+r)
    (pattern : ∀ a b, r+2*a<n → r+2*b<n →
      cmp w (r+2*a) (r+2*b) = cmp v a b) : Free w n := by
  intro s p hp hl g
  have div := zig.width hp hl g
  let i := (s+1-r)/2
  have base : s ≤ r+2*i ∧ r+2*i ≤ s+1 := by unfold i; omega
  apply free i (p/2) (by omega) (by omega)
  intro a b ha hb
  have c := g (r+2*(i+a)-s) (r+2*(i+b)-s) (by omega) (by omega)
  rw [show s+(r+2*(i+a)-s)=r+2*(i+a) by omega,
      show s+(r+2*(i+b)-s)=r+2*(i+b) by omega,
      show s+p+(r+2*(i+a)-s)=r+2*(i+p/2+a) by omega,
      show s+p+(r+2*(i+b)-s)=r+2*(i+p/2+b) by omega] at c
  rw [pattern _ _ (by omega) (by omega), pattern _ _ (by omega) (by omega)] at c
  exact c

end Super
