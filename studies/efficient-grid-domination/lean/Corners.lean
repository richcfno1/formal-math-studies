import Distance

namespace Grid

variable {n : ℕ}

def Corner (x : V n) := (x.1.val=0 ∨ x.1.val=n-1) ∧ (x.2.val=0 ∨ x.2.val=n-1)

def Row (x y : V n) := x.1.val=y.1.val

theorem corner_of_far {x y : V n} (h : D x y=2*(n-1)) : Corner x := by
  unfold D span at h
  unfold Corner
  omega

theorem corner_ext {x y : V n} (hx : Corner x) (hy : Corner y)
    (p : x.1.val=0 ↔ y.1.val=0) (q : x.2.val=0 ↔ y.2.val=0) : x=y := by
  unfold Corner at *
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem one_eq {x y : V n} (hx : Corner x) (hy : Corner y) (hn : 2 ≤ n)
    (d : D x y=n-1) : x.1.val=y.1.val ↔ x.2.val≠y.2.val := by
  unfold Corner at *
  unfold D span at d
  omega

theorem second_ext {x y z : V n} (hx : Corner x) (hy : Corner y) (hz : Corner z)
    (hn : 2 ≤ n) (p : D x y=n-1) (q : D x z=n-1)
    (r : x.1.val=y.1.val ↔ x.1.val=z.1.val) : y=z := by
  have s := (one_eq hx hy hn p).symm.trans (r.trans (one_eq hx hz hn q))
  unfold Corner at hx hy hz
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem determines {a b : V n} (p : a.1.val=0) (q : a.2.val=0)
    (s : b.1.val=0) (t : b.2.val=n-1) {f g : Auto n}
    (h : f.val a=g.val a) (k : f.val b=g.val b) : f=g := by
  apply Subtype.ext
  apply Equiv.ext
  intro v
  let w := g.val.symm (f.val v)
  have e : g.val w=f.val v := g.val.apply_symm_apply _
  have A := isometry g w a
  have B := isometry g w b
  rw [e,←h,isometry] at A
  rw [e,←k,isometry] at B
  have W : v=w := by
    unfold D span at A B
    rw [p,q] at A
    rw [s,t] at B
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact e.symm.trans (congrArg g.val W.symm)

theorem eight (hn : 2 ≤ n) : Nat.card (Auto n) ≤ 8 := by
  let l : Fin n := ⟨0,by omega⟩
  let u : Fin n := ⟨n-1,by omega⟩
  let a : V n := (l,l)
  let b : V n := (l,u)
  have A (f : Auto n) : Corner (f.val a) :=
    corner_of_far (y:=f.val (u,u)) (by rw [isometry]; simp [a,l,u,D,span,two_mul])
  have B (f : Auto n) : Corner (f.val b) :=
    corner_of_far (y:=f.val (u,l)) (by rw [isometry]; simp [b,l,u,D,span,two_mul])
  have C (f : Auto n) : D (f.val a) (f.val b)=n-1 := by
    rw [isometry]
    simp [a,b,l,u,D,span]
  let code (f : Auto n) : Bool × Bool × Bool :=
    (decide ((f.val a).1.val=0),decide ((f.val a).2.val=0),
     decide ((f.val a).1.val=(f.val b).1.val))
  have inj : Function.Injective code := by
    intro f g h
    simp [code] at h
    have e := corner_ext (A f) (A g) h.1 h.2.1
    have d := C g
    have r := h.2.2
    rw [← e] at d r
    exact determines (a:=a) (b:=b) rfl rfl rfl rfl e (second_ext (A f) (B f) (B g) hn (C f) d r)
  apply (Nat.card_le_card_of_injective code inj).trans
  simp [Nat.card_eq_fintype_card]

end Grid
