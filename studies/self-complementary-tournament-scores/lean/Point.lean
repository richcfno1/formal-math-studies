import Pivot
namespace Score
noncomputable section
open Finset

structure First (r : Bool) (n : ℕ) where
  e : W
  y : W
  i : ℕ
  p : Exc e
  by' : Bal y
  hi : i < e.length
  len : e.length + y.length = 2*n
  test : Pass r (e++y)

def K (r : Bool) (n : ℕ) := Nat.card (First r n)

theorem First.same {r : Bool} {n : ℕ} {x y : First r n}
    (h : x.e = y.e) (g : x.y = y.y) (t : x.i = y.i) : x=y := by
  cases x; cases y
  simp only at h g t
  subst_vars; rfl

instance firstFinite (r : Bool) (n : ℕ) : Finite (First r n) := by
  let f : First r n → Slice AnyWalk n × Fin (2*n) := fun x =>
    (⟨x.e++x.y,by rw [List.length_append,x.len], x.p.bal.add x.by',trivial⟩,
      ⟨x.i,by have := x.hi;have := x.len;omega⟩)
  refine Finite.of_injective f ?_
  intro x y e
  have q : x.e++x.y=y.e++y.y := congrArg (fun z => z.1.1) e
  have t : x.i=y.i := congrArg (fun z => z.2.1) e
  obtain ⟨a,b⟩ := x.p.unique y.p q
  exact First.same a b t

theorem zero_K (r : Bool) : K r 0 = 0 := by
  have : IsEmpty (First r 0) := ⟨by
    intro x
    have := x.hi
    have := x.len
    omega⟩
  simp [K]

theorem k_bounds (n : ℕ) : K true n ≤ K false n ∧ K false n ≤ 2*K true n := by
  constructor
  · let f : First true n → First false n := fun x =>
      ⟨x.e,x.y,x.i,x.p,x.by',x.hi,x.len,by simp [Pass]⟩
    exact Nat.card_le_card_of_injective f fun _ _ h =>
      First.same (congrArg (First.e (r:=false)) h) (congrArg (First.y (r:=false)) h) (congrArg (First.i (r:=false)) h)
  · classical
    let f : First false n → Bool × First true n := fun x =>
      if h : 0 ≤ area (x.e++x.y) then
        (true,⟨x.e,x.y,x.i,x.p,x.by',x.hi,x.len,fun _ => h⟩)
      else
        (false,⟨flip x.e,flip x.y,x.i,x.p.swap,by simpa [Bal] using x.by',
          by simpa using x.hi,by simpa using x.len,by
            intro _
            have b : ht (x.e++x.y) = 0 := x.p.bal.add x.by'
            have q := flip_area (x.e++x.y)
            rw [b,flip_add] at q
            norm_num at q
            omega⟩)
    have inj : Function.Injective f := by
      intro x y e
      unfold f at e
      split at e <;> split at e
      · have eq := (Prod.mk.inj e).2
        exact First.same (congrArg (First.e (r:=true)) eq) (congrArg (First.y (r:=true)) eq) (congrArg (First.i (r:=true)) eq)
      · simp at e
      · simp at e
      · have eq := (Prod.mk.inj e).2
        refine First.same ?_ ?_ (congrArg (First.i (r:=true)) eq)
        · simpa using congrArg (fun z => flip z.e) eq
        · simpa using congrArg (fun z => flip z.y) eq
    have z := Nat.card_le_card_of_injective f inj
    rw [Nat.card_prod,show Nat.card Bool = 2 by simp] at z
    exact z

structure Bundle (r : Bool) (n : ℕ) where
  x : W
  e : W
  u : W
  v : W
  i : ℕ
  bx : Bal x
  gx : Accept r x
  p : Exc e
  bu : Bal u
  pu : Pit r u
  bv : Bal v
  gv : Accept r v
  hi : i < e.length
  len : x.length + e.length + u.length + v.length = 2*n
  test : Pass r (e++(u++x))

theorem Bundle.same {r : Bool} {n : ℕ} {x y : Bundle r n}
    (a : x.x=y.x) (b : x.e=y.e) (c : x.u=y.u) (d : x.v=y.v) (e : x.i=y.i) : x=y := by
  cases x; cases y
  simp only at a b c d e
  subst_vars; rfl

def join (r : Bool) (n : ℕ) : Bundle r n → Slice (Accept r) n × Fin (2*n) :=
  fun w => (⟨w.x++(w.e++(w.u++w.v)),by
    simp only [List.length_append]; have := w.len;omega,
    w.bx.add (w.p.bal.add (w.bu.add w.bv)),
    (pivot_valid w.bx w.p w.bu w.pu w.gv).mpr ⟨w.gx,w.test⟩⟩,
    ⟨w.x.length+w.i,by have := w.hi; have := w.len;omega⟩)

theorem join_bij (r : Bool) (n : ℕ) : Function.Bijective (join r n) := by
  constructor
  · intro w z h
    have e : w.x++(w.e++(w.u++w.v))=z.x++(z.e++(z.u++z.v)) :=
      congrArg (fun t => t.1.1) h
    have i : w.x.length+w.i=z.x.length+z.i := congrArg (fun t => t.2.1) h
    have := w.hi
    have := z.hi
    obtain ⟨p,q,t⟩ := marked_unique w.bx w.p z.bx z.p e (by omega) (by omega)
    obtain ⟨a,b⟩ := pivot_unique w.bu w.pu w.gv z.bu z.pu z.gv t
    rw [p] at i
    exact Bundle.same p q a b (by omega)
  · rintro ⟨⟨w,len,bw,gw⟩,⟨t,ht⟩⟩
    obtain ⟨x,e,y,bx,p,by',rfl,l,h⟩ := marked_split w bw t (by omega)
    obtain ⟨u,v,bu,pu,bv,gv,rfl⟩ := pivot r by'
    obtain ⟨gx,s⟩ := (pivot_valid bx p bu pu gv).mp gw
    simp only [List.length_append] at len
    refine ⟨⟨x,e,u,v,t-x.length,bx,gx,p,bu,pu,bv,gv,by omega,by omega,s⟩,?_⟩
    exact Prod.ext rfl (Fin.ext (Nat.add_sub_of_le l))

end
end Score
