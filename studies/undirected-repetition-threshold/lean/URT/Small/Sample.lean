import URT.Small.Long

namespace URT.Small

namespace Config

variable {c : Config} {v : Bits} {i p r : Nat}

def digits (c : Config) (i : Nat) : Sym := ((c.plane false).testBit i,(c.plane true).testBit i)

theorem sampleIndex (h : c.Algebra) (z : c.Fixed v) (a : Nat) :
    ∃ b, b+c.cells ≤ c.n ∧ ∀ j, j<c.cells → c.seed.testBit (b+j)=v (a+j) := by
  have k := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.cover
    _ (member (v a))) _ (member (v (a+1)))) _ (member (v (a+2)))
  rw [cleanFixed h z a,cleanFixed h z (a+1),Bool.and_self,Bool.not_true,Bool.false_or] at k
  obtain ⟨b,_,t⟩ := List.any_eq_true.mp k
  rw [fits,Bool.and_eq_true,decide_eq_true_eq] at t
  refine ⟨b,t.1,?_⟩
  intro j d
  rw [beq_iff_eq.mp (List.all_eq_true.mp t.2 j (List.mem_range.mpr d))]
  have := h.cellBounds
  rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl <;> rfl

theorem bitCell (h : c.Algebra) (z : c.Fixed v) (x : Bool) (a b : Nat) (e : c.seed.testBit b=v a)
    (hb : b<c.n) (j : Nat) (d : j<c.width) :
    (c.plane x).testBit (c.width*b+j) = Rule.side x (c.T v (c.width*a+j)) := by
  have n := Nat.mul_pos h.dpos h.fpos
  have u := indexLeft n j d
  have w := Nat.mod_lt j n
  have m := indexLeft h.dpos _ w
  rw [plane,bit_packed h.wpos,Nat.mul_add_div h.wpos,Nat.div_eq_of_lt d,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt d,decide_eq_true hb,Bool.true_and,e,super,
    bit_packed n,decide_eq_true u,Bool.true_and,packet,bit_packed h.dpos,decide_eq_true m,Bool.true_and]
  have id : c.T v (c.width*a+j) =
      c.g.tile (c.f.tile (c.f.tile (v a) (j/(c.g.n*c.f.n))).1
        (j%(c.g.n*c.f.n)/c.g.n)).1 (j%(c.g.n*c.f.n)%c.g.n) := by
    have p : c.width*a+j = c.g.n*(c.f.n*(c.f.n*a+j/(c.g.n*c.f.n))+
        j%(c.g.n*c.f.n)/c.g.n)+j%(c.g.n*c.f.n)%c.g.n := by
      rw [Nat.mul_add c.g.n,← Nat.mul_assoc c.g.n c.f.n,Nat.mul_add (c.g.n*c.f.n),
        ← Nat.mul_assoc (c.g.n*c.f.n)]
      have := Nat.div_add_mod j (c.g.n*c.f.n)
      have := Nat.div_add_mod (j%(c.g.n*c.f.n)) c.g.n
      unfold width
      omega
    rw [p,T,Rule.position h.gOK _ _ _ (Nat.mod_lt _ h.dpos),atBit h z _ _ m,atBit h z _ _ u]
  rw [id]
  cases x <;> rfl

theorem cell (h : c.Algebra) (z : c.Fixed v) (a b : Nat) (e : c.seed.testBit b=v a)
    (hb : b<c.n) (j : Nat) (d : j<c.width) :
    c.digits (c.width*b+j)=c.T v (c.width*a+j) := by
  apply Prod.ext
  · exact bitCell h z false a b e hb j d
  exact bitCell h z true a b e hb j d

theorem withinSample (h : c.Algebra) (i : Nat) (hi : i<c.starts) :
    i+(c.limit+c.height) ≤ c.len := by
  have a := h.cellBounds
  have t := h.room
  have z : c.width*(c.n-c.cells)+c.width*c.cells=c.len := by
    rw [← Nat.mul_add, Nat.sub_add_cancel a.2.2]
    rfl
  rw [starts,Nat.mul_succ] at hi
  omega

theorem sample (h : c.Algebra) (z : c.Fixed v) (i : Nat) :
    ∃ b, b<c.starts ∧ ∀ j, j<c.limit+c.height → c.digits (b+j)=c.T v (i+j) := by
  obtain ⟨b,m,e⟩ := sampleIndex h z (i/c.width)
  have u := Nat.mod_lt i h.wpos
  refine ⟨c.width*b+i%c.width,?_,?_⟩
  · rw [starts,Nat.mul_succ]
    have := Nat.mul_le_mul_left c.width (show b ≤ c.n-c.cells by omega)
    omega
  intro j d
  have k : i%c.width+j < c.width*c.cells := by have := h.room; omega
  have vj := indexLeft h.wpos _ k
  let q := (i%c.width+j)/c.width
  have f := cell h z _ _ (e q vj) (by unfold q; omega) _
    (Nat.mod_lt (i%c.width+j) h.wpos)
  rw [Nat.mul_add,Nat.mul_add c.width (i/c.width)] at f
  unfold q at f
  rw [Nat.add_assoc,Nat.div_add_mod,Nat.add_assoc,Nat.div_add_mod,
    ← Nat.add_assoc,← Nat.add_assoc,Nat.div_add_mod] at f
  exact f

end Config

end URT.Small
