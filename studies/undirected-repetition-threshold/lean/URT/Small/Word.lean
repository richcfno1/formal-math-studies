import URT.Small.Local

namespace URT.Small

namespace Config
variable {c : Config} {v : Bits}

/-- The first k-1 letters are numbered 1,...,k-1. The letter k is
represented by the unused label 0 in Fin k. -/
def W (c : Config) (v : Bits) : Nat → Nat
  | 0 => 1
  | i+1 => c.Y v i

theorem head (h : c.Algebra) (v : Bits) (j : Nat) (b : j < c.k-1) : c.W v j=j+1 := by
  cases j with
  | zero => rfl
  | succ j =>
    have e := (flows h v).slot 0 j (by omega)
    rw [Nat.zero_add] at e
    rw [W,Y,e]
    exact congrArg (fun i => c.S v 0 i) (by omega : 2+j=j+1+1)

theorem emit (h : c.Algebra) (v : Bits) (i : Nat) :
    c.W v (c.k-1+i)=c.S v i (rank (c.T v i)) := by
  have := h.size
  rw [show c.k-1+i=i+(c.k-2)+1 by omega,W,Y,(flows h v).out]

theorem Wbound (h : c.Algebra) (v : Bits) (i : Nat) : c.W v i < c.k := by
  have := h.size
  cases i with
  | zero => rw [W]; omega
  | succ i => exact ((flows h v).bij i).bound 2 (by omega)

def decoded (c : Config) (h : c.Algebra) : Nat → Fin c.k :=
  fun i => ⟨c.W (c.sequence h) i,Wbound h _ _⟩

def lastBit (c : Config) (p : Bool) := (c.f.tile p (c.f.n-1)).1

theorem lastTwice (h : c.Algebra) : c.lastBit (c.lastBit false)=false := by
  have n : c.lastBit false ≠ c.lastBit true := by
    intro e
    apply h.fOK.last
    apply Prod.ext e
    simp [Rule.tile,Rule.bits,h.twoLetters.1,h.twoLetters.2]
  cases a : c.lastBit false
  · exact a
  cases b : c.lastBit true
  · rfl
  exact (n (a.trans b.symm)).elim

theorem previous (h : c.Algebra) (z : c.Fixed v) (a : Nat) :
    v (c.f.n*a+(c.f.n-1)) = c.lastBit (v a) :=
  atBit h z a _ (by have := h.fpos; omega)

/-- Every prefix of the fixed point occurs after a 1. Expanding twice
retains this property because the final-letter map is a permutation. -/
theorem returns (h : c.Algebra) (z : c.Fixed v) (m : Nat) :
    ∃ a, v a=false ∧ Fwd v 0 (a+1) m := by
  induction m with
  | zero =>
    obtain ⟨j,u,_⟩ := h.twice
    exact ⟨j.val,by rw [← Nat.zero_add j.val,← Nat.mul_zero c.f.n,atBit h z _ _ (by omega),z.1,u],
      fun _ j => (Nat.not_lt_zero _ j).elim⟩
  | succ m ih =>
    by_cases s : m=0
    · obtain ⟨j,u,w⟩ := h.twice
      have e (a : Nat) (l : a<c.f.n) : v a = (c.f.tile false a).1 := by
        simpa [z.1] using atBit h z 0 a l
      refine ⟨j.val,(e _ (by omega)).trans u,?_⟩
      intro i l
      rw [show i=0 by omega,Nat.zero_add,Nat.zero_add,Nat.add_zero,z.1,e _ (by omega),w]
    obtain ⟨a,b,d⟩ := ih
    let w := c.f.n*a+(c.f.n-1)
    have u := h.fpos
    refine ⟨c.f.n*w+(c.f.n-1),?_,?_⟩
    · rw [previous h z,show v w=c.lastBit (v a) from previous h z a,b,lastTwice h]
    have r := segmentBit h z (segmentBit h z d)
    rw [Nat.mul_zero,Nat.mul_zero] at r
    have l : c.f.n*(c.f.n*(a+1))=c.f.n*w+(c.f.n-1)+1 := by
      have t : c.f.n*(a+1)=w+1 := by rw [Nat.mul_succ]; unfold w; omega
      rw [t,Nat.mul_succ]
      omega
    rw [l] at r
    have t := Nat.mul_le_mul_right m h.fOK.width
    have j := Nat.le_mul_of_pos_left (c.f.n*m) u
    exact fun i l => r i (by omega)

theorem appears (h : c.Checked ps) (z : c.Fixed v) (m : Nat) :
    ∃ b, ∀ j, j<m → c.Y v (b+j)=c.S v (b+1) (c.W v j) := by
  obtain ⟨a,e,d⟩ := returns h.alg z m
  let b := c.g.n*a+(c.g.n-1)
  have lim := h.alg.dpos
  have f : b+1=c.g.n*(a+1) := by unfold b; rw [Nat.mul_succ]; omega
  have l : (c.T v b).2=false := by
    unfold b
    rw [T,Rule.position h.alg.gOK _ _ _ (by omega),e,h.alg.start]
  refine ⟨b,?_⟩
  intro j r
  cases j with
  | zero =>
    rw [W]
    exact ((flows h.alg v).right (signals h z) b l).symm
  | succ j =>
    have g := Rule.push h.alg.gOK d
    rw [Nat.mul_zero,← f] at g
    have a := Nat.le_mul_of_pos_left m lim
    rw [show b+j.succ=b+1+j by omega,W,Y,read,(flows h.alg v).segment (b+1) j (c.T v) _
      2 (by have := h.alg.size; omega)]
    · rfl
    exact fun w p => by simpa [T] using (g w (by omega)).symm

/-- The infinite word specified by the two substitutions, including its
initial distinct k-1 letters, obeys both directed bounds. -/
theorem theoremFive (h : c.Checked ps) : Safe (c.decoded h.alg) := by
  intro i p r a d t
  let v := c.sequence h.alg
  have z : c.Fixed v := fixed h.alg
  obtain ⟨b,e⟩ := appears h z (i+p+r)
  apply safeY h z (i:=b+i) a d
  rcases t with t|t
  · left
    intro j l
    rw [Nat.add_assoc b, Nat.add_assoc b i p, Nat.add_assoc b, e _ (by omega),e _ (by omega)]
    exact congrArg (c.S v (b+1)) (congrArg Fin.val (t j l))
  right
  intro j l
  rw [Nat.add_assoc b,Nat.add_assoc b i p,Nat.add_assoc b,e _ (by omega),e _ (by omega)]
  exact congrArg (c.S v (b+1)) (congrArg Fin.val (t j l))

theorem upper (h : c.Checked ps) : Upper c.k := ⟨c.decoded h.alg,theoremFive h⟩

end Config

end URT.Small
