import Intermediate.Sheet

namespace Variable.Table
open Uniform

def GoodContext (c : Table) (u : Bits) : Prop :=
  ∀ x, ∃ b t j, (b.bit || t.bit) = true ∧ j < b.len c.q ∧
    ∀ l, l < c.H → u (x+l) = (c.packedPair b t).testBit (j+l)

def pick (v : Bool) (marked : Bool) : Kind :=
  if v then .one else if marked then .extra else .zero

def stream (c : Table) (b t : Kind) (j edit l : Nat) :=
  pick ((c.packedPair b t).testBit (j+l)) (decide (l = edit))

def emit (c : Table) (f : Nat → Kind) : Nat → Nat
  | 0 => 0
  | l+1 => (c.code (f 0) &&& low ((f 0).len c.q)) |||
    (c.emit (fun i => f (i+1)) l <<< (f 0).len c.q)

def span (c : Table) := c.q*c.H

abbrev Links := Kind → Kind → Nat

def link (c : Table) (addr : Links) (b t : Kind) (j l : Nat) : Nat :=
  (addr b t >>> (32*(j*(c.H+1)+l))) % 4294967296

def checkEntry (c : Table) (ss : List Sheet) (addr : Links) (b t : Kind)
    (j l : Nat) : Bool :=
  let key := c.link addr b t j l
  let z := ss.getD (key/65536) ⟨0,0,0,[]⟩
  let r := key%65536
  let w := c.stream b t j l
  decide (r+c.span ≤ z.len) &&
  ((z.mask >>> r) &&& low ((w 0).len c.q) == low ((w 0).len c.q)) &&
  ((z.bits >>> r) &&& low c.span == c.emit w c.H &&& low c.span)

def checkPair (c : Table) (ss : List Sheet) (addr : Links) (b t : Kind) : Bool :=
  (List.range (b.len c.q)).all fun j =>
    (List.range (c.H+1)).all (c.checkEntry ss addr b t j)

structure Local (c : Table) : Prop where
  short : c.H ≤ c.q
  space : c.q+1 + c.stop + c.e*c.stop/c.d ≤ c.span
  tests : ∃ (ss : List Sheet) (addr : Links),
    (ss.all fun z => z.valid c.a c.d c.e c.stop) = true ∧
    ∀ b t, (Kind.bit b || Kind.bit t) = true → c.checkPair ss addr b t = true

variable {c : Table} {m k : Nat} {u : Bits} (h : c.Checked) (P : Plan c.q m k c.H u)

theorem contexts (base : Law u) (size : c.H ≤ c.q) : c.GoodContext (expandV h P) := by
  intro i
  obtain ⟨x,lo,hi⟩ := P.interval h.alg.qpos i
  rw [P.inc] at hi
  refine ⟨P.sym x,P.sym (x+1),i-P.B x,by rw [P.src,P.src]; exact (base x).1,by omega,?_⟩
  intro l hl
  rw [← pair h P x _ (by omega),show P.B x+(i-P.B x+l) = i+l by omega]

theorem emit_at (f : Nat → Kind) (x K : Nat)
    (src : ∀ i, i < K → P.sym (x+i) = f i) (j : Nat) (hj : j < c.q*K) :
    expandV h P (P.B x+j) = (c.emit f K).testBit j := by
  induction K generalizing f x j with
  | zero => simp at hj
  | succ K ih =>
    have eq : P.sym x = f 0 := src 0 (by omega)
    have sz := Kind.size c.q (f 0)
    rw [Nat.mul_succ] at hj
    rw [emit,Nat.testBit_or,Nat.testBit_and,bit_low,Nat.testBit_shiftLeft]
    by_cases lt : j < (f 0).len c.q
    · rw [eval h P _ _ (by rwa [eq]), eq]
      simp only [bits,decide_eq_true lt,decide_eq_false (Nat.not_le.mpr lt)]
      simp
    · have le : (f 0).len c.q ≤ j := by omega
      simp only [decide_eq_false lt, Bool.and_false, decide_eq_true le,Bool.true_and,
        Bool.false_or]
      rw [← ih (fun i => f (i+1)) (x+1) (fun l hl => by
        rw [show x+1+l = x+(l+1) by omega]; exact src (l+1) (by omega)) _ (by omega),
        P.inc,eq,show P.B x + (f 0).len c.q + (j-(f 0).len c.q) = P.B x+j by omega]

theorem one_mark (x : Nat) :
    ∃ e, e ≤ c.H ∧ ∀ i, i < c.H → P.sym (x+i) = pick (u (x+i)) (decide (i=e)) := by
  have aux (i : Nat) (ne : P.sym (x+i) ≠ Kind.extra) :
      P.sym (x+i) = pick (u (x+i)) false := by
    rw [← P.src]
    cases hh : P.sym (x+i) <;> first | rfl | contradiction
  by_cases haveE : ∃ i, i < c.H ∧ P.sym (x+i) = Kind.extra
  · obtain ⟨e,he,ee⟩ := haveE
    refine ⟨e,by omega,?_⟩
    intro i hi
    by_cases same : i = e
    · rw [same,← P.src,ee]; simp [pick,Kind.bit]
    rw [decide_eq_false same]
    apply aux
    intro neq
    by_cases lo : i < e
    · exact P.sep (x+i) (x+e) (by omega) (by omega) neq ee
    · exact P.sep (x+e) (x+i) (by omega) (by omega) ee neq
  · refine ⟨c.H,Nat.le_refl _,fun i hi => ?_⟩
    rw [decide_eq_false (Nat.ne_of_lt hi)]
    exact aux i (fun eq => haveE ⟨i,hi,eq⟩)

theorem getSheet {ss : List Sheet} (n : Nat) (nonempty : 0 < (ss.getD n ⟨0,0,0,[]⟩).len) :
    ss.getD n ⟨0,0,0,[]⟩ ∈ ss := by
  induction ss generalizing n with
  | nil => simp [List.getD] at nonempty
  | cons a tail ih =>
    cases n with
    | zero => simp [List.getD]
    | succ n =>
      simp only [List.getD,List.getElem?_cons_succ] at nonempty ⊢
      exact List.mem_cons_of_mem _ (ih n nonempty)

theorem shortV {s : States} (tr : Loop c.a m u s)
    (loc : c.Local) (ctx : c.GoodContext u) (i p : Nat) (hp : 0 < p) (small : p < c.stop) :
    ¬ Match (read (liftV h P s)) i p (c.e*p/c.d+1) := by
  obtain ⟨x,lo,hi⟩ := P.interval h.alg.qpos i
  rw [P.inc] at hi
  obtain ⟨b,t,j,allowed,jl,hj⟩ := ctx x
  obtain ⟨l,hl,hmark⟩ := one_mark P x
  let f := c.stream b t j l
  have src : ∀ o, o < c.H → P.sym (x+o) = f o := by
    intro o ho
    rw [hmark _ ho,hj _ ho]; rfl
  obtain ⟨ss,addr,valid,all⟩ := loc.tests
  have ch := List.all_eq_true.mp
    (List.all_eq_true.mp (all b t allowed) j (List.mem_range.mpr jl))
    l (List.mem_range.mpr (by omega))
  let key := c.link addr b t j l
  let z := ss.getD (key/65536) ⟨0,0,0,[]⟩
  let r := key%65536
  have chk : (r+c.span ≤ z.len) ∧
      (z.mask >>> r) &&& low ((f 0).len c.q) = low ((f 0).len c.q) ∧
      (z.bits >>> r) &&& low c.span = c.emit f c.H &&& low c.span := by
    simp only [checkEntry,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ch
    exact ⟨ch.1.1,ch.1.2,ch.2⟩
  have sz := loc.space
  have posZ : 0 < z.len := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.mul_pos h.alg.qpos h.depth) (Nat.le_add_left c.span r)) chk.1
  have test : z.valid c.a c.d c.e c.stop = true :=
    List.all_eq_true.mp valid z (getSheet (key/65536) posZ)
  have zbits : ∀ o, o < c.span → expandV h P (P.B x+o) = (z.bits >>> r).testBit o := by
    intro o ho
    rw [emit_at h P f x c.H src o ho]
    have hit := congrArg (fun val : Nat => val.testBit o) chk.2.2
    simpa only [Nat.testBit_and,bit_low,decide_eq_true ho,Bool.and_true] using hit.symm
  have eq : P.sym x = f 0 := src 0 h.depth
  let off := i-P.B x
  have active : z.mask.testBit (r+off) = true := by
    have lt : off < (f 0).len c.q := by rw [← eq]; unfold off; omega
    have hit := congrArg (fun val : Nat => val.testBit off) chk.2.1
    simpa only [Nat.testBit_and,bit_low,decide_eq_true lt,Bool.and_true,
      Nat.testBit_shiftRight] using hit
  have cover : off+p+c.e*p/c.d ≤ c.span := by
    have := Nat.div_le_div_right (c:=c.d) (Nat.mul_le_mul_left c.e (Nat.le_of_lt small))
    have := Kind.size c.q (P.sym x)
    unfold off; omega
  have proof := Sheet.safe h.alg.apos test chk.1 (loop h P tr).toTracks zbits
    p hp small cover active
  rw [show P.B x + off = i by unfold off; omega] at proof
  exact proof
end Variable.Table
