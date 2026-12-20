import Alignment

namespace Singleton

def Direction (e : ℤ) := e=1 ∨ e= -1

variable {c : Col} {u v : Row} {s t : Bool} {i j e : ℤ}

theorem eligible (d : Direction e) :
    okay (tile s (i-e)) (tile s i) (tile s (i+e)) := by
  have h : ∀ (a : Bool) (b : Ph),
      okay (tile a (b.val-e)) (phase a b) (tile a (b.val+e)) := by
    rcases d with rfl | rfl <;> decide +kernel
  have := congrIdx i
  rw [sameTile (i:=i-e) (j:=(idx i).val-e) (by omega),
      sameTile (i:=i+e) (j:=(idx i).val+e) (by omega)]
  exact h _ _

theorem adj (d : Direction e) (r) :
    (tile s i).x r=0 ↔ (tile s (i+e)).x r ≠ 0 := by
  have h : ∀ (a : Bool) (b : Ph) n,
      (phase a b).x n=0 ↔ (tile a (b.val+e)).x n ≠ 0 := by
    rcases d with rfl | rfl <;> decide +kernel
  have := congrIdx i
  rw [sameTile (i:=i+e) (j:=(idx i).val+e) (by omega)]
  exact h _ _ _

theorem neighbors (h : outside (tile s i).x (tile t j) v) :
    s=t ∧ ∃ d : ℤ, Direction d ∧ j%6=(i+d)%6 := by
  have H : ∀ a b x y,
      (∀ r, (phase b y).x r=0 →
        (phase a x).x r ≠ 0 ∧ (phase a x).x r ≠ (phase b y).y r) →
      a=b ∧ (((y.val:ℤ)-(x.val:ℤ))%6=1 ∨ ((y.val:ℤ)-(x.val:ℤ))%6=5) := by decide +kernel
  have h' := H s t (idx i) (idx j) (by
    intro r z
    have w := h r
    unfold tile at w
    rw [z] at w
    exact ⟨(covered_triple w).2.2.2.1,(covered_triple w).2.1⟩)
  have := congrIdx i
  have := congrIdx j
  rcases h' with ⟨p,q|q⟩
  · exact ⟨p,1,Or.inl rfl,by omega⟩
  exact ⟨p,-1,Or.inr rfl,by omega⟩

theorem aligned (h : inside c) (a : cost c ≤ 7) (b : fits (tile s i).x c.x)
    (r : Fin 6) (e : (tile s i).x r=0) : c.y r=(tile s i).y r := by
  have t := inside_bound h
  have z := fits_size b
  rw [sizeX] at z
  unfold cost at a
  by_cases q : total c.x=3
  · have H := z.2 q.symm
    exact allCompat s i c.y (by omega) (by intro m; rw [H]; exact h _) r e
  obtain ⟨u,j,Y,p⟩ := core h (by omega)
  obtain ⟨rfl,l⟩ := strongStrong p b (by omega)
  rw [Y,sameTile (i:=i) l]

theorem extension (d : Direction e) (h : outside (tile s (i-e)).x (tile s i) v) :
    fits (tile s (i+e)).x v := by
  intro r p
  have z := (adj (s:=s) (i:=i) d r).mpr p
  have w := h r
  have u := (eligible (s:=s) (i:=i) d).2 r
  rw [z] at w u
  exact unique w u

theorem twoHits (d : Direction e) (a : cost c ≤ 7) (b : fits (tile s i).x c.x)
    (hc : inside c) (h : outside (tile s (i-e)).x c v) :
    2 ≤ hits (tile s (i+e)).x v := by
  have l (r : Fin 6) :
      1 ≤ mass (c.x r) + point ((tile s (i+e)).x r) (v r) := by
    by_cases q : c.x r=0
    · have z : (tile s i).x r=0 := by by_contra n; exact n ((b r n).symm.trans q)
      have o := h r
      rw [q,aligned hc a b r z] at o
      have u := (eligible (s:=s) (i:=i) d).2 r
      rw [z] at u
      simp [point,unique o u,(adj (s:=s) (i:=i) d r).mp z]
    rw [(mass_pos _).mpr q]
    omega
  have m := inside_bound hc
  have := l 0
  have := l 1
  have := l 2
  have := l 3
  have := l 4
  have := l 5
  unfold cost at a
  unfold total at a m
  unfold hits
  omega

theorem reverse_out (h : outside u c v) : outside v c u :=
  fun r => covered_symm (h r)

theorem weakDifferent (d : Direction e) {b : ℤ} (h : Direction b)
    (x : fits (tile s (i-e)).x u) (y : fits (tile s (i-b)).x v)
    (z : fits c.x (tile s i).x) (o : outside u c v) :
    b= -e := by
  obtain ⟨r,p⟩ := outer_zero (u:=(tile s i).x) (by rw [sizeX]; decide)
  have l : c.x r=0 := by by_contra n; exact n ((z r n).symm.trans p)
  have a := o r
  rw [l] at a
  have q : (tile s (i-e)).x r ≠ 0 := by
    have H := (adj (s:=s) (i:=i) (e:=-e) (by unfold Direction at *; omega) r).mp p
    rwa [←sub_eq_add_neg] at H
  by_contra n
  have u : b=e := by unfold Direction at *; omega
  subst b
  exact (covered_triple a).1 ((x r q).trans (y r q).symm)

end Singleton
