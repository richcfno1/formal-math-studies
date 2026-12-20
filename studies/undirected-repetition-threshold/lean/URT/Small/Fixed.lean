import URT.Small.Block

namespace URT.Small

namespace Config
variable {c : Config} {v : Bits}

theorem Algebra.dpos (h : c.Algebra) : 0 < c.g.n := h.gOK.pos
theorem Algebra.fpos (h : c.Algebra) : 0 < c.f.n := h.fOK.pos
theorem Algebra.wpos (h : c.Algebra) : 0 < c.width :=
  Nat.mul_pos (Nat.mul_pos h.dpos h.fpos) h.fpos

def Fixed (c : Config) (v : Bits) := v 0=false ∧ ∀ i, c.f.bin v i = v i

def sequence (c : Config) (h : c.Algebra) : Bits
  | 0 => false
  | i+1 => (c.f.tile (sequence c h ((i+1)/c.f.n)) ((i+1)%c.f.n)).1
termination_by i => i
decreasing_by exact Nat.div_lt_self (by omega) h.fOK.width

theorem fixed (h : c.Algebra) : c.Fixed (c.sequence h) := by
  constructor
  · rw [sequence]
  intro i
  cases i with
  | zero =>
    unfold Rule.bin Rule.apply
    rw [Nat.zero_div,Nat.zero_mod,sequence,h.first]
  | succ i =>
    conv => rhs; rw [sequence]
    rfl

theorem replace (z : c.Fixed v) : c.f.bin v = v := funext z.2

theorem firstBit (z : c.Fixed v) (i : Nat) : (c.f.apply v i).1=v i := z.2 i

theorem secondBit (h : c.Algebra) (v : Bits) (i : Nat) : (c.f.apply v i).2=false := by
  simp only [Rule.apply,Rule.tile,Rule.bits,h.twoLetters.1,h.twoLetters.2]
  simp

theorem liftBit (h : c.Algebra) (z : c.Fixed v) {i p r : Nat} (m : Fwd v i p r) :
    Fwd (c.f.apply v) i p r := by
  intro j a
  apply Prod.ext
  · rw [firstBit z,firstBit z,m j a]
  rw [secondBit h,secondBit h]

theorem atBit (h : c.Algebra) (z : c.Fixed v) (i j : Nat) (a : j<c.f.n) :
    v (c.f.n*i+j) = (c.f.tile (v i) j).1 := by
  rw [← firstBit z,Rule.position h.fOK _ _ _ a]

theorem segmentBit (h : c.Algebra) (z : c.Fixed v) {i p r : Nat} (m : Fwd v i p r) :
    Fwd v (c.f.n*i) (c.f.n*p) (c.f.n*r) := by
  intro j a
  exact (firstBit z _).symm.trans ((congrArg Prod.fst (Rule.push h.fOK m j a)).trans (firstBit z _))

theorem cleanFixed (h : c.Algebra) (z : c.Fixed v) (i : Nat) :
    c.allowed (v i) (v (i+1)) = true := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : i=0
    · rw [e,z.1]; simp [allowed]
    have a := ih (i/c.f.n) (Nat.div_lt_self (by omega) h.fOK.width)
    have k := List.all_eq_true.mp (List.all_eq_true.mp h.clean _ (member (v (i/c.f.n))))
      _ (member (v (i/c.f.n+1)))
    rw [a,Bool.not_true,Bool.false_or] at k
    have u := List.all_eq_true.mp k _ (List.mem_range.mpr (Nat.mod_lt i h.fpos))
    rw [← firstBit z i,← firstBit z (i+1),Rule.slide h.fOK v i 1 (by have := h.fpos; omega),
      show c.f.apply v i = _ from Rule.slide h.fOK v i 0 (by omega)]
    exact u

def T (c : Config) (v : Bits) := c.g.apply v
def S (c : Config) (v : Bits) := run c.k (c.T v)
def Y (c : Config) (v : Bits) := read (c.S v)

theorem flows (h : c.Algebra) (v : Bits) : Tracks c.k (c.T v) (c.S v) :=
  track h.size _

theorem bijRen (h : c.Algebra) : Perm c.k c.ren where
  bound x hx := h.permBound ⟨x,hx⟩
  inj x y a b e := h.permInj ⟨x,a⟩ ⟨y,b⟩ e
  onto y hy := by
    obtain ⟨x,e⟩ := h.permOnto ⟨y,hy⟩
    exact ⟨x.val,x.isLt,e⟩

theorem blockStep (h : c.Algebra) (v : Bits) (i x : Nat) (a : x<c.k) :
    c.S v (c.g.n*(i+1)) x = c.S v (c.g.n*i) (c.act (v i) x) := by
  rw [Nat.mul_succ]
  exact (flows h v).segment _ _ _ (fun j b => Rule.position h.gOK v i j b) x a

theorem largeStep (h : c.Algebra) (z : c.Fixed v) (i x : Nat) (a : x<c.k) :
    c.S v (c.g.n*c.f.n*(i+1)) x = c.S v (c.g.n*c.f.n*i) (c.child (v i) x) := by
  rw [Nat.mul_succ]
  apply (flows h v).segment _ _ _ _ x a
  intro j b
  rw [T,Rule.apply,Nat.mul_assoc,Nat.mul_add_div h.dpos,Nat.mul_add_mod,atBit h z i _ (indexLeft h.dpos _ b)]
  rfl

theorem intertwine (h : c.Algebra) (z : c.Fixed v) (i x : Nat) (a : x<c.k) :
    c.S v (c.g.n*i) (c.ren x) = c.ren (c.S v (c.g.n*c.f.n*i) x) := by
  induction i generalizing x with
  | zero => simp [S,run]
  | succ i ih =>
    have q : c.act (v i) (c.ren x) = c.ren (c.child (v i) x) := h.cross (v i) ⟨x,a⟩
    rw [blockStep h _ _ _ ((bijRen h).bound _ a),largeStep h z _ _ a,q]
    apply ih
    unfold child
    exact (runPerm h.size _ _).bound _ a

theorem undo (h : c.Algebra) (z : c.Fixed v) {i p : Nat}
    (e : Same c.k (c.S v) (c.g.n*(c.f.n*i)) (c.g.n*(c.f.n*p))) :
    Same c.k (c.S v) (c.g.n*i) (c.g.n*p) := by
  intro x a
  obtain ⟨w,b,rfl⟩ := (bijRen h).onto x a
  have m := e w b
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_add] at m
  rw [← Nat.mul_add,intertwine h z _ _ b,intertwine h z _ _ b,m]

end Config

end URT.Small
