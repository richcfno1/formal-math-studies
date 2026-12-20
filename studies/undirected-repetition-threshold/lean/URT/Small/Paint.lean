import URT.Small.Signals

namespace URT.Small

variable {k i p r a x y n : Nat} {z : Plane} {c : Config} {v : Bits} {ps : List Plane}

def Plane.val (z : Plane) (i x : Nat) :=
  if x=0 then z.left.testBit i else if x=1 then z.right.testBit i else z.front.testBit (i+(x-2))

theorem maskLogic :
    ∀ l h v L H V x y : Bool,
      (x,y) ≠ (true,true) →
      ((L ^^ h ^^ ((l ^^ h) && (x || y))) ||
      (H ^^ v ^^ ((v ^^ h) && y)) ||
      (V ^^ l ^^ ((l ^^ h) && x) ^^ ((l ^^ v) && y))) = false →
      L = (if rank (x,y)=0 then h else l) ∧
      H = (if rank (x,y)=2 then h else v) ∧
      V = (if rank (x,y)=0 then l else if rank (x,y)=1 then h else v) := by decide

theorem Plane.next (h : z.valid a x y n = true) (b : i < n)
    (u : (x.testBit i,y.testBit i) ≠ (true,true)) :
    let d := rank (x.testBit i,y.testBit i)
    z.left.testBit (i+1) = (if d=0 then z.right.testBit i else z.left.testBit i) ∧
    z.right.testBit (i+1) = (if d=2 then z.right.testBit i else z.front.testBit i) ∧
    z.front.testBit (i+a) = (if d=0 then z.left.testBit i else if d=1 then z.right.testBit i
      else z.front.testBit i) := by
  unfold Plane.valid at h
  have e := congrArg (fun z : Nat => z.testBit i) (beq_iff_eq.mp h)
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftRight,
    Nat.add_comm 1 i,Nat.add_comm a i,bit_low,decide_eq_true b,Bool.and_true,Nat.zero_testBit] at e
  exact maskLogic _ _ _ _ _ _ _ _ u e

theorem Plane.shift (h : c.Checked ps) (m : z ∈ ps) (b : i<c.len)
    (x : Nat) (a : x<c.k) :
    z.val (i+1) x = z.val i (tau c.k (c.digits i) x) := by
  have t := h.valid
  simp only [Config.valid,Bool.and_eq_true] at t
  obtain ⟨L,H,V⟩ := Plane.next (List.all_eq_true.mp t.2 _ m) b (Config.well h i)
  have := h.alg.size
  have := rank_le (c.digits i)
  change z.left.testBit _ = (if rank (c.digits i)=0 then _ else _) at L
  change z.right.testBit _ = (if rank (c.digits i)=2 then _ else _) at H
  change z.front.testBit _ = (if rank (c.digits i)=0 then _ else if rank (c.digits i)=1 then _ else _) at V
  by_cases j : x=0
  · subst x
    rw [val,ite_eq_left rfl,L,tau,val]
    repeat' first | rfl | split | omega
  by_cases g : x=1
  · subst x
    rw [val,ite_eq_right j,ite_eq_left rfl,H,tau,val]
    repeat' first | rfl | split | omega
  rw [val,ite_eq_right j,ite_eq_right g,tau,ite_eq_right (by omega)]
  by_cases f : x+1<c.k
  · rw [ite_eq_left f,val,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact congrArg z.front.testBit (by omega)
  rw [ite_eq_right f,show i+1+(x-2)=i+(c.k-2) by omega,V,val]
  split
  · rfl
  split
  · rfl
  rw [show rank (c.digits i)-2=0 by omega,Nat.add_zero]

theorem Plane.project (h : c.Checked ps) (m : z ∈ ps)
    (b : a<c.starts) (e : ∀ j, j<c.limit+c.height → c.digits (a+j)=c.T v (i+j)) :
    ∃ paint : Nat → Bool, ∀ j, j<c.limit+c.height →
      paint (c.Y v (i+j)) = z.front.testBit (a+j) := by
  have fit := Config.withinSample h.alg a b
  have f := Config.flows h.alg v
  have init (u : Nat) : ∃ colour, ∀ x, x<c.k → c.S v i x=u → colour=z.val a x := by
    by_cases d : u<c.k
    · obtain ⟨y,l,rfl⟩ := (f.bij i).onto u d
      exact ⟨z.val a y,fun x r k => congrArg (z.val a) ((f.bij i).inj _ _ l r k.symm)⟩
    exact ⟨false,fun x r k => (d (k ▸ (f.bij i).bound x r)).elim⟩
  let paint := fun u => Classical.choose (init u)
  have q (j : Nat) (l : j<c.limit+c.height) (x : Nat) (r : x<c.k) :
      paint (c.S v (i+j) x)=z.val (a+j) x := by
    induction j generalizing x with
    | zero => exact Classical.choose_spec (init (c.S v i x)) x r rfl
    | succ j ih =>
      rw [← Nat.add_assoc,f.step _ _ r,ih (by omega) _ ((tauPerm h.alg.size _).bound _ r),
        ← Nat.add_assoc,Plane.shift h m (by omega) x r,e j (by omega)]
  exact ⟨paint,fun j l => q _ l 2 (by have := f.size; omega)⟩

end URT.Small
