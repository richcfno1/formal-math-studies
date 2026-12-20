import Edges

namespace Grid

variable {r : ℕ}

theorem retained (f : Fin r → Bool) {x y a b : ℤ}
    (hx : 0 ≤ x ∧ x < 4*r) (hy : 0 ≤ y ∧ y < 4*r)
    (p : Step x y a b) (q : Mark (extend f) a b) (h : ¬Mark (extend f) x y) :
    (0 ≤ a ∧ a < 4*r) ∧ (0 ≤ b ∧ b < 4*r) := by
  have A := top f (t:=y)
  have B := bottom f hy.1 hy.2
  have C := left f hx.1 hx.2
  have D := right f hx.1 hx.2
  grind [Step]

def paint (f : Fin r → Bool) (v : V (4*r)) := Mark (extend f) (X v) (Y v)

theorem single (f : Fin r → Bool) {v u w : V (4*r)}
    (a : Adj v u) (b : paint f u) (c : Adj v w) (d : paint f w) : u=w := by
  obtain ⟨j,k⟩ := one_mark (extend f) a c b d
  exact coords u w j k

theorem good (f : Fin r → Bool) : Efficient (paint f) := by
  refine ⟨?_, fun _ _ _ _ => single f⟩
  intro v hv
  obtain ⟨a,b,p,q⟩ := exists_mark (extend f) (X v) (Y v)
  have t := inside v
  push_cast at t
  obtain ⟨u,w⟩ := retained f ⟨t.1,t.2.1⟩ t.2.2 p q hv
  obtain ⟨y,j,k⟩ := vertex (n:=4*r) (a:=a) (b:=b)
    (by push_cast; exact u) (by push_cast; exact w)
  have e : Adj v y := by unfold Adj; rw [j,k]; exact p
  have g : paint f y := by unfold paint; rw [j,k]; exact q
  exact ⟨y,⟨e,g⟩,fun _ h => single f h.1 h.2 e g⟩

def encode (f : Fin r → Bool) : Solution (4*r) := ⟨paint f,good f⟩

theorem recover (f : Fin r → Bool) (i : Fin r) :
    Mark (extend f) 0 (4*i.val+2) ↔ f i=true := by
  rw [markB (extend f) (x:=0) (y:=4*i.val+2) (by omega),show (4*(i.val:ℤ)+2-0)/4=i.val by omega,read]
  simp

theorem distinguish (r : ℕ) : Function.Injective (encode (r:=r)) := by
  intro f g he
  funext i
  have hi := i.isLt
  obtain ⟨y,j,k⟩ := vertex (n:=4*r) (a:=0) (b:=4*i.val+2)
    (by push_cast; exact ⟨trivial, by omega⟩) (by push_cast; omega)
  have e : paint f y ↔ paint g y := by
    change (encode f).val y ↔ (encode g).val y
    rw [he]
  unfold paint at e
  rw [j,k,recover,recover] at e
  exact Bool.eq_iff_iff.mpr e

theorem labelled (r : ℕ) : 2^r ≤ Nat.card (Solution (4*r)) := by
  have h := Nat.card_le_card_of_injective _ (distinguish r)
  simpa [Nat.card_eq_fintype_card] using h

end Grid
