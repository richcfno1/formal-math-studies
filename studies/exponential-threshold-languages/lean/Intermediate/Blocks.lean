import Intermediate.Plan

namespace Variable
open Uniform

structure Table extends Config where
  extra : Nat
  d : Nat
  e : Nat
  H : Nat

namespace Table

def code (c : Table) (b : Kind) := if b = .extra then c.extra else c.word b.bit
def bits (c : Table) (b : Kind) : Bits := (c.code b).testBit
def packedPair (c : Table) (b t : Kind) : Nat :=
  (c.code b &&& low (b.len c.q)) ||| (c.code t <<< b.len c.q)

def kinds := [Kind.zero,Kind.one,Kind.extra]

theorem mem (b : Kind) : b ∈ kinds := by cases b <;> simp [kinds]

def tag (c : Table) (b t : Kind) (i k : Nat) : Nat :=
  (c.packedPair b t >>> i) &&& low k

def syncTest (c : Table) : Bool :=
  kinds.all fun b => kinds.all fun t =>
    !(b.bit || t.bit) || (List.range (b.len c.q)).all fun i =>
      kinds.all fun r =>
        (i == 0 && decide (b = r)) ||
        !(c.tag b t i (r.len c.q) == (c.code r &&& low (r.len c.q)))

def lawTest (c : Table) : Bool :=
  kinds.all fun b => kinds.all fun t =>
    !(b.bit || t.bit) || (List.range (b.len c.q)).all fun i =>
      let v := (c.packedPair b t).testBit
      (v i || v (i+1)) && !(v i && v (i+1) && v (i+2))

structure Checked (c : Table) : Prop where
  alg : c.toConfig.Algebra
  wide : ∀ x : Fin (c.a+1),
    tau c.a false (c.ren x.val) = c.ren (flow c.a (c.bits .extra) (c.q+1) x.val)
  sync : c.syncTest = true
  law : c.lawTest = true
  width : 3 ≤ c.a ∧ c.a+10 ≤ c.q
  rate : 0 < c.e ∧ c.e ≤ c.d
  depth : 0 < c.H

variable {c : Table}

theorem Checked.cross (h : c.Checked) (b : Kind) (x : Nat) (hx : x ≤ c.a) :
    tau c.a b.bit (c.ren x) = c.ren (flow c.a (c.bits b) (b.len c.q) x) := by
  cases b
  · exact h.alg.cross false ⟨x,by omega⟩
  · exact h.alg.cross true ⟨x,by omega⟩
  · exact h.wide ⟨x,by omega⟩

theorem pair_low (c : Table) (b t : Kind) (j : Nat) (lt : j < b.len c.q) :
    (c.packedPair b t).testBit j = c.bits b j := by
  simp [packedPair,Nat.testBit_or,Nat.testBit_and,bit_low,Nat.testBit_shiftLeft,lt,
    Nat.not_le.mpr lt,bits]

theorem pair_high (c : Table) (b t : Kind) (j : Nat) :
    (c.packedPair b t).testBit (b.len c.q+j) = c.bits t j := by
  simp [packedPair,Nat.testBit_or,Nat.testBit_and,bit_low,Nat.testBit_shiftLeft,bits, show ¬ b.len c.q+j < b.len c.q by omega]

end Table

namespace Plan
variable {q m k H : Nat} {u : Bits} (P : Plan q m k H u)

theorem mono {x y : Nat} (h : x ≤ y) : P.B x ≤ P.B y := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [P.inc]
    omega

theorem lt (hq : 0 < q) {x y : Nat} (h : x < y) : P.B x < P.B y := by
  have he := P.mono (show x+1 ≤ y from h)
  rw [P.inc] at he
  have := Kind.size q (P.sym x)
  omega

theorem interval (hq : 0 < q) (i : Nat) : ∃ x, P.B x ≤ i ∧ i < P.B (x+1) := by
  induction i with
  | zero => exact ⟨0, by rw [P.start]; omega, by rw [P.inc,P.start]; have := Kind.size q (P.sym 0); omega⟩
  | succ i ih =>
    obtain ⟨x,lo,hi⟩ := ih
    by_cases h : i+1 = P.B (x+1)
    · exact ⟨x+1, by omega, by rw [h]; exact P.lt hq (by omega)⟩
    · exact ⟨x,by omega,by omega⟩

noncomputable def loc (hq : 0 < q) (i : Nat) := Classical.choose (P.interval hq i)

theorem at_loc (hq : 0 < q) (i : Nat) :
    P.B (P.loc hq i) ≤ i ∧ i < P.B (P.loc hq i + 1) :=
  Classical.choose_spec (P.interval hq i)

theorem unique (hq : 0 < q) {x i : Nat} (lo : P.B x ≤ i) (hi : i < P.B (x+1)) :
    P.loc hq i = x := by
  obtain ⟨a,b⟩ := P.at_loc hq i
  by_cases e : P.loc hq i < x
  · have := P.mono (show P.loc hq i + 1 ≤ x from e)
    omega
  by_cases f : x < P.loc hq i
  · have := P.mono (show x + 1 ≤ P.loc hq i from f)
    omega
  omega

end Plan

namespace Table
variable {c : Table} {m k : Nat} {u : Bits}
    (h : c.Checked) (P : Plan c.q m k c.H u)

noncomputable def expandV (h : c.Checked) (P : Plan c.q m k c.H u) : Bits :=
  fun i =>
    let x := P.loc h.alg.qpos i
    c.bits (P.sym x) (i-P.B x)

noncomputable def liftV (h : c.Checked) (P : Plan c.q m k c.H u) (s : States) : States :=
  fun i z =>
    let x := P.loc h.alg.qpos i
    s x (c.ren (flow c.a (c.bits (P.sym x)) (i-P.B x) z))

theorem eval (x j : Nat) (lt : j < (P.sym x).len c.q) :
    expandV h P (P.B x + j) = c.bits (P.sym x) j := by
  have e := P.unique h.alg.qpos (i := P.B x+j) (x := x) (by omega) (by rw [P.inc]; omega)
  simp [expandV,e]

theorem evalS (s : States) (x j z : Nat) (lt : j < (P.sym x).len c.q) :
    liftV h P s (P.B x + j) z = s x (c.ren (flow c.a (c.bits (P.sym x)) j z)) := by
  have e := P.unique h.alg.qpos (i := P.B x+j) (x := x) (by omega) (by rw [P.inc]; omega)
  simp [liftV,e]

theorem boundary (s : States) (x z : Nat) : liftV h P s (P.B x) z = s x (c.ren z) :=
  evalS h P s x 0 z (Nat.lt_of_lt_of_le h.alg.qpos (Kind.size _ _).1)

theorem pair (x j : Nat) (lt : j < (P.sym x).len c.q + c.q) :
    expandV h P (P.B x+j) = (c.packedPair (P.sym x) (P.sym (x+1))).testBit j := by
  by_cases hj : j < (P.sym x).len c.q
  · rw [eval h P x j hj,pair_low _ _ _ _ hj]
  let d := j-(P.sym x).len c.q
  have eq : j = (P.sym x).len c.q + d := by unfold d; omega
  have := Kind.size c.q (P.sym (x+1))
  rw [eq, pair_high, ← Nat.add_assoc, ← P.inc, eval h P (x+1) d (by omega)]

theorem loop {s : States} (base : Loop c.a m u s) :
    Loop c.a (c.q*m+k) (expandV h P) (liftV h P s) := by
  have decomp (i : Nat) : ∃ x j, i = P.B x+j ∧ j < (P.sym x).len c.q := by
    obtain ⟨x,l,r⟩ := P.interval h.alg.qpos i
    rw [P.inc] at r
    exact ⟨x,i-P.B x,by omega,by omega⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i
    exact (base.bij _).comp (h.alg.ren_perm.comp (flow_perm h.alg.apos _ _))
  · intro i z hz
    obtain ⟨x,j,rfl,lt⟩ := decomp i
    rw [eval h P _ _ lt,evalS h P s _ _ _ lt,Nat.add_assoc]
    by_cases he : j+1 = (P.sym x).len c.q
    · rw [he,← P.inc,boundary,base.step _ _ (h.alg.ren_perm.bound _ hz),← P.src,
          h.cross _ _ hz,← he,flow]
    · rw [evalS h P s _ _ _ (by omega),flow]
  · intro i
    obtain ⟨x,j,rfl,lt⟩ := decomp i
    rw [Nat.add_right_comm,← P.rep,eval h P _ _ (by rw [P.per]; exact lt),P.per,eval h P _ _ lt]
  · intro i z hz
    obtain ⟨x,j,rfl,lt⟩ := decomp i
    rw [Nat.add_right_comm,← P.rep,evalS h P s _ _ _ (by rw [P.per]; exact lt),P.per,
      base.ret _ _ (h.alg.ren_perm.bound _ ((flow_perm h.alg.apos _ _).bound _ hz)),
      evalS h P s _ _ _ lt]

end Table
end Variable
