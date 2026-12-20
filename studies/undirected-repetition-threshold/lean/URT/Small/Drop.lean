import URT.Small.Fixed

namespace URT.Small

namespace Config
variable {c : Config} {v : Bits} {i p r : Nat}

def Kernel (c : Config) (v : Bits) (i p r : Nat) :=
  Same c.k (c.S v) (c.g.n*i) (c.g.n*p) ∧ Fwd v i p r

theorem firstDrop (h : c.Algebra)
    (e : Same c.k (c.S v) i p) (m : Fwd (c.T v) i p r)
    (l : c.g.n ≤ r) :
    p=c.g.n*(p/c.g.n) ∧ c.Kernel v (i/c.g.n) (p/c.g.n) (r/c.g.n) := by
  have d := Rule.align h.gOK l m
  refine ⟨d,?_⟩
  rw [d] at m e
  have a := Rule.down h.gOK m
  refine ⟨?_,a⟩
  have u := Rule.push h.gOK a
  have j : i%c.g.n ≤ c.g.n * (r/c.g.n) :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt i h.dpos))
      (Nat.le_mul_of_pos_right _ ((Nat.le_div_iff_mul_le h.dpos).mpr (by simpa)))
  apply (flows h v).recover u _ j
  rw [Nat.div_add_mod]
  exact e

theorem descend (h : c.Algebra) (z : c.Fixed v) (a : c.Kernel v i p r) (l : c.f.n ≤ r) :
    p=c.f.n*(p/c.f.n) ∧ c.Kernel v (i/c.f.n) (p/c.f.n) (r/c.f.n) := by
  obtain ⟨e,m⟩ := a
  have w := liftBit h z m
  have d := Rule.align h.fOK l w
  refine ⟨d,?_⟩
  rw [d] at w e
  have b := Rule.down h.fOK w
  refine ⟨undo h z ?_,b⟩
  have u := Rule.push h.gOK (segmentBit h z b)
  have j : i%c.f.n ≤ c.f.n * (r/c.f.n) :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt i h.fpos))
      (Nat.le_mul_of_pos_right _ ((Nat.le_div_iff_mul_le h.fpos).mpr (by simpa)))
  apply (flows h v).recover u _ (Nat.mul_le_mul_left c.g.n j)
  rw [← Nat.mul_add,Nat.div_add_mod]
  exact e

theorem scaleDown (h : c.Algebra) (r : Nat) :
    c.g.n*r+c.spare ≤ c.f.n*(c.g.n*(r/c.f.n)+c.spare) := by
  have f := h.fpos
  have b := h.spareBounds.1
  have z := Nat.mul_le_mul_left c.g.n (Nat.mod_lt r f)
  have v := Nat.mul_le_mul_left (c.f.n-1) b
  have e : c.g.n*r=c.f.n*(c.g.n*(r/c.f.n))+c.g.n*(r%c.f.n) := by
    rw [Nat.mul_left_comm,← Nat.mul_add,Nat.div_add_mod]
  rw [Nat.mul_add]
  rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul,Nat.mul_comm _ c.g.n] at v
  rw [Nat.mul_succ] at z
  have t := Nat.le_mul_of_pos_right c.g.n f
  have := Nat.le_mul_of_pos_left c.spare f
  omega

theorem originScale (h : c.Algebra) (r : Nat) (m : c.k ≤ r) :
    r ≤ c.f.n * (c.g.n*((r-c.k)/c.g.n/c.f.n)+c.spare) := by
  have a := Nat.div_add_mod (r-c.k) c.g.n
  have aa := Nat.mod_lt (r-c.k) h.dpos
  have b := Nat.div_add_mod ((r-c.k)/c.g.n) c.f.n
  have bb := Nat.mod_lt ((r-c.k)/c.g.n) h.fpos
  have t := Nat.mul_le_mul_left c.g.n (show
    (r-c.k)/c.g.n+1 ≤ c.f.n*((r-c.k)/c.g.n/c.f.n)+c.f.n by omega)
  rw [Nat.mul_succ,Nat.mul_add,Nat.mul_left_comm c.g.n c.f.n] at t
  rw [Nat.mul_add]
  have := h.spareBounds.2.2
  omega

theorem shrinkPeriod (h : c.Algebra) (a : 0 < p) (d : p=c.f.n*(p/c.f.n)) :
    0 < p/c.f.n ∧ p/c.f.n < p := by
  refine ⟨?_, Nat.div_lt_self a h.fOK.width⟩
  exact Nat.pos_of_ne_zero (fun u => by rw [u,Nat.mul_zero] at d; omega)

theorem promote {D H B C P : Nat} (e : P=H*D) (g : c.g.n*D ≥ (c.k-2)*B)
    (t : C ≤ H*B) : (c.k-2)*C ≤ c.g.n*P := by
  rw [e, Nat.mul_left_comm c.g.n H]
  apply Nat.le_trans (Nat.mul_le_mul_left (c.k-2) t)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left H g

/-- The finite bound used both for ordinary comparisons and for the
short base of the induction on kernel repetitions. -/
def Direct (c : Config) (v : Bits) :=
  ∀ i p, 0 < p → p < c.limit → ¬Fwd (c.Y v) i p (c.cap p+1)

end Config

end URT.Small
