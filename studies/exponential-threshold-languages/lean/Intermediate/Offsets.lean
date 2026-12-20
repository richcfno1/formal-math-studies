import Intermediate.Sector
import Intermediate.Drift

namespace Variable.Table
open Uniform

abbrev Paint := Kind → Nat → Plane

def proj (c : Table) (b : Kind) (j x : Nat) :=
  c.ren (flow c.a (c.bits b) j x)

def validColor (c : Table) (b : Kind) (x : Nat) (p : Plane) : Bool :=
  p.valid c.a (c.code b) (b.len c.q) &&
  ((List.range c.a).all fun j => p.visible.testBit j == (c.ren j == x)) &&
  (p.hidden.testBit 0 == (c.ren c.a == x))

def colors (c : Table) (f : Paint) : Bool :=
  kinds.all fun b => (List.range (c.a+1)).all fun x => c.validColor b x (f b x)

variable {c : Table} {f : Paint}

theorem project_bit (h : c.Checked) (data : c.colors f = true) (b : Kind)
    (z : Nat) (hz : z ≤ c.a) (i : Nat) (hi : i < b.len c.q) (x : Nat) (hx : x < c.a) :
    (f b z).visible.testBit (i+x) = (c.proj b i x == z) := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp data _ (mem b)) z
    (List.mem_range.mpr (by omega))
  simp only [validColor, Bool.and_eq_true,beq_iff_eq] at ok
  have state (j : Nat) (hj : j ≤ b.len c.q) (y : Nat) (hy : y ≤ c.a) :
      (if y < c.a then (f b z).visible.testBit (j+y) else (f b z).hidden.testBit j) =
        (c.proj b j y == z) := by
    induction j generalizing y with
    | zero =>
      simp only [Nat.zero_add,proj,flow,id_eq]
      split
      · rename_i lt
        exact beq_iff_eq.mp (List.all_eq_true.mp ok.1.2 y (List.mem_range.mpr lt))
      · rw [show y=c.a by omega]; exact ok.2
    | succ j ih =>
      have h0 := ih (by omega) 0 (by omega)
      have ha := ih (by omega) c.a (by omega)
      have pos := h.alg.apos
      simp only [pos,ite_true,Nat.add_zero,Nat.lt_irrefl,ite_false] at h0 ha
      have step := Plane.next ok.1.1 j (by omega)
      unfold proj at *
      simp only [flow]
      by_cases front : y+1 < c.a
      · rw [ite_eq_left (by omega : y < c.a),tau,ite_eq_left front,
          show j+1+y = j+(y+1) by omega]
        simpa only [front,ite_true] using ih (by omega) (y+1) (by omega)
      by_cases low : y < c.a
      · rw [ite_eq_left low,tau,ite_eq_right front,ite_eq_left low,show j+1+y=j+c.a by omega,
           step.1,h0,ha,bits]
        cases (c.code b).testBit j <;> rfl
      · rw [ite_eq_right low,tau,ite_eq_right front,ite_eq_right low,step.2,h0,ha,bits]
        cases (c.code b).testBit j <;> rfl
  simpa only [hx,ite_true] using state i (by omega) x (by omega)

def width (c : Table) := c.q+c.a+1

/-- Each bit i represents offsets i mod w and i mod (w+1). -/
def strip (width : Nat) (z : Nat) := blow width z (width.log2+1)

def leftP (c : Table) (f : Paint) (b : Kind) (z : Nat) :=
  strip c.width (f b z).visible
def rightP (c : Table) (f : Paint) (b : Kind) (z : Nat) :=
  strip (c.width+1) (f b z).visible

def pairAllowed (c : Table) (b t : Kind) : Nat :=
  strip c.width (low (b.len c.q)) &&& strip (c.width+1) (low (t.len c.q)) &&&
    low ((c.width+1)*c.width)

/-- At visible position j the parent letters x and y must satisfy
    x+3 = y+D+t modulo a+1 for some 0 ≤ t ≤ 6. -/
def residue (c : Table) (f : Paint) (b g : Kind) (r : Nat) : Nat :=
  unionMask (c.a+1) fun y =>
    c.leftP f b ((y+r+(c.a-2))%(c.a+1)) &&& c.rightP f g y

def corridor (c : Table) (f : Paint) (b g : Kind) (r : Nat) : Nat :=
  unionMask 7 fun t => c.residue f b g ((r+t)%(c.a+1))

def driftMask (c : Table) (f : Paint) (b g : Kind) : Nat :=
  unionMask (c.a+1) fun r => runMask (c.corridor f b g r) (c.a-1) 12

def moving (c : Table) (f : Paint) (b g : Kind) (x : Nat) : Nat :=
  spread (unionMask 3 fun j => c.leftP f b (x+j) ^^^ c.rightP f g (x+j)) (c.a-1) 12

def groupBits (c : Table) (f : Paint) (b : Kind) (v : Nat) :=
  unionMask (c.a+1) (fun y => if 8*y/(c.a+1) = v then (f b y).visible else 0)

def wideResidue (c : Table) (f : Paint) (b g : Kind) (z : Nat) :=
  unionMask 8 fun y =>
    strip c.width (c.groupBits f b ((y+z+7)%8)) &&&
      strip (c.width+1) (c.groupBits f g y)

def wideMask (c : Table) (f : Paint) (b g : Kind) :=
  unionMask 8 fun r => runMask (unionMask 4 fun t => c.wideResidue f b g ((r+t)%8)) (c.a-1) 12

def checkMove (c : Table) (f : Paint) (b g : Kind) :=
  if c.a < 23 then c.driftMask f b g else c.wideMask f b g

def compare (c : Table) (f : Paint) (b g : Kind) : Bool :=
  (c.pairAllowed b g &&& c.moving f b g 0 &&& c.moving f b g 3 &&&
    c.moving f b g 6 &&& c.checkMove f b g) == 0

structure Offset (c : Table) (f : Paint) (b g : Kind) (i j r : Nat) : Prop where
  active : (c.pairAllowed b g).testBit r = true
  lhs : ∀ x z, x < c.a → z ≤ c.a →
    (c.leftP f b z).testBit (r+x) = (c.proj b i x == z)
  rhs : ∀ x z, x < c.a → z ≤ c.a →
    (c.rightP f g z).testBit (r+x) = (c.proj g j x == z)

theorem offset (h : c.Checked) (data : c.colors f = true) (sz : c.width+1 ≤ 4096)
    (b g : Kind) {i j : Nat} (hi : i < b.len c.q) (hj : j < g.len c.q) :
    ∃ r, c.Offset f b g i j r := by
  have := Kind.size c.q b
  have := Kind.size c.q g
  have wi : i < c.width := by unfold width; omega
  have wj : j < c.width+1 := by unfold width; omega
  obtain ⟨r,hr,ri,rj⟩ := pair_index wi wj
  have : c.a ≤ 4096 := by unfold width at sz; omega
  have W1 : c.width+1 ≤ 2^(c.width.log2+1) := Nat.lt_log2_self
  have W2 : c.width ≤ 2^((c.width+1).log2+1) := Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_log2_self)
  have left (x z : Nat) (hx : x < c.a) :
      (strip c.width z).testBit (r+x) = z.testBit (i+x) := by
    have l1 := Nat.mod_lt r (show 0 < c.width by omega)
    have l2 := Nat.div_add_mod r c.width
    rw [ri] at l2
    have w : i+x < c.width := by unfold width; omega
    have w0 := (Nat.div_lt_iff_lt_mul (show 0 < c.width by omega)).mpr hr
    have l3 := Nat.mul_le_mul_left c.width (show r/c.width+1 ≤ 2^(c.width.log2+1) by omega)
    rw [Nat.mul_succ] at l3
    rw [strip,blow_bit _ _ (by rw [Nat.mul_comm (2^_)]; omega),← Nat.mod_add_mod,
      ri,Nat.mod_eq_of_lt w]
  have right (x z : Nat) (hx : x < c.a) :
      (strip (c.width+1) z).testBit (r+x) = z.testBit (j+x) := by
    have l2 := Nat.div_add_mod r (c.width+1)
    rw [rj] at l2
    have w : j+x < c.width+1 := by unfold width; omega
    rw [Nat.mul_comm] at hr
    have w0 := (Nat.div_lt_iff_lt_mul (show 0 < c.width+1 by omega)).mpr hr
    have l3 := Nat.mul_le_mul_left (c.width+1) (show r/(c.width+1)+1 ≤ 2^((c.width+1).log2+1) by omega)
    rw [Nat.mul_succ] at l3
    rw [strip,blow_bit _ _ (by rw [Nat.mul_comm (2^_)]; omega),← Nat.mod_add_mod,
      rj,Nat.mod_eq_of_lt w]
  refine ⟨r,?_,?_,?_⟩
  · have L := left 0 (low (b.len c.q)) h.alg.apos
    have R := right 0 (low (g.len c.q)) h.alg.apos
    simp only [Nat.add_zero,bit_low,decide_eq_true hi,decide_eq_true hj] at L R
    simp only [pairAllowed,Nat.testBit_and,bit_low,decide_eq_true hr,L,R]; rfl
  · intro x z hx hz
    rw [leftP,left x _ hx,project_bit h data b z hz i hi x hx]
  · intro x z hx hz
    rw [rightP,right x _ hx,project_bit h data g z hz j hj x hx]

end Variable.Table
