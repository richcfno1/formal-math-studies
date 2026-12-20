import Intermediate.Separate
import Intermediate.Variable

namespace Variable.Table
open Uniform

def cutoff (c : Table) := c.a*(c.a-1)

structure Nearby (c : Table) : Prop where
  short : c.H ≤ c.q
  space : c.q+1 + c.cutoff + c.e*c.cutoff/c.d ≤ c.span
  tests : ∃ (ss : List Sheet) (addr : Links),
    (ss.all fun z => z.valid c.a c.d c.e c.cutoff) = true ∧
    ∀ b t, (Kind.bit b || Kind.bit t) = true → c.checkPair ss addr b t = true

variable {c : Table} {m k : Nat} {u : Bits} (h : c.Checked) (P : Plan c.q m k c.H u)


theorem shorter {s : States} (tr : Loop c.a m u s)
    (loc : c.Nearby) (ctx : c.GoodContext u) (i p : Nat) (hp : 0 < p) (small : p < c.cutoff) :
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
  have test : z.valid c.a c.d c.e c.cutoff = true :=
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

private theorem medium {s : States} (hs : c.Separation) (tr : Loop c.a m u s)
    (law : Law u) (good : c.Safe m s) (i p : Nat)
    (le : c.cutoff ≤ p) (sm : p < c.stop) (half : 2*p ≤ c.q*m+k) :
    ¬ Match (read (liftV h P s)) i p (c.e*p/c.d+1) := by
  intro hit
  have ha := hs.alphabet
  have qpos := h.alg.qpos
  have low : c.q+1 ≤ p := Nat.le_trans hs.small le
  have num : c.a ≤ c.e*p/c.d+1 := by
    rw [hs.rateD,hs.rateE,Nat.one_mul]
    unfold cutoff at le
    rw [Nat.mul_comm] at le
    have := (Nat.le_div_iff_mul_le (by omega : 0 < c.a)).mpr le
    omega
  obtain ⟨x,lx,hx⟩ := P.interval qpos i
  obtain ⟨y,ly,hy⟩ := P.interval qpos (i+p)
  have xinc := P.inc x
  have yinc := P.inc y
  have bx := Kind.size c.q (P.sym x)
  have by' := Kind.size c.q (P.sym y)
  have ge : x < y := by
    apply Nat.lt_of_not_ge
    intro bad
    have := P.mono bad
    omega
  have top : y < x+m := by
    apply Nat.lt_of_not_ge
    intro bad
    have e := P.mono bad
    rw [P.rep] at e
    omega
  have dx : y ≤ x+(2*c.a+6) := by
    apply Nat.le_of_not_gt
    intro bad
    have inc (j : Nat) : P.B (x+1)+c.q*j ≤ P.B (x+1+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc (x+1),P.inc (x+1+j)]
        have := Kind.size c.q (P.sym (x+1+j))
        omega
    have hstep := Nat.le_trans (inc (2*c.a+6)) (P.mono (show x+1+(2*c.a+6) ≤ y by omega))
    have := hs.large
    omega
  have ip : i-P.B x < (P.sym x).len c.q := by omega
  have jp : i+p-P.B y < (P.sym y).len c.q := by omega
  apply separated h hs tr law good (v:=x) (D:=y-x) (by omega) (by omega) (by omega) ip jp
  intro z hz
  have eq := (loop h P tr).equal_states hit 0 (by omega) z (by omega)
  have a := evalS h P s _ _ z ip
  have b := evalS h P s _ _ z jp
  rw [Nat.add_sub_of_le lx] at a
  rw [Nat.add_sub_of_le ly] at b
  rw [Nat.add_zero,Nat.add_zero,a,b] at eq
  rw [Nat.add_sub_of_le (Nat.le_of_lt ge)]
  exact eq

structure Mini (c : Table) : Prop extends c.Checked, c.Nearby, c.Separation where
  seed : Config.avoids c.base c.m = true
  noTriple : (List.range c.m).all (fun j => !(c.base j && c.base (j+1) && c.base (j+2))) = true
  count : c.H+2 ≤ c.m
  baseCtx : ∀ x : Fin c.m, ∃ j : Fin c.q, ∀ l : Fin c.H,
    c.base (x.val+l.val) = (c.packedPair .zero .one).testBit (j.val+l.val)
  baseTest : ∃ ps, c.baseTest ps = true

theorem mini_init (h : c.Mini) : c.Works c.m := by
  have hl := Config.base_loop h.alg
  refine ⟨h.alg.mpos,_,_,hl,?_,?_,?_⟩
  · intro i
    have a := List.all_eq_true.mp h.seed (i%c.m) (List.mem_range.mpr (Nat.mod_lt i h.alg.mpos))
    have b := List.all_eq_true.mp h.noTriple (i%c.m) (List.mem_range.mpr (Nat.mod_lt i h.alg.mpos))
    constructor
    · simpa [Config.base,Nat.mod_add_mod] using a
    · simpa only [Config.base,Nat.mod_mod,Nat.mod_add_mod,Bool.not_eq_true'] using b
  · intro i
    obtain ⟨j,e⟩ := h.baseCtx ⟨i%c.m,Nat.mod_lt i h.alg.mpos⟩
    refine ⟨.zero,.one,j.val,rfl,j.isLt,fun l lt => ?_⟩
    simpa only [Config.base,Nat.mod_add_mod] using e ⟨l,lt⟩
  · obtain ⟨ps,ok⟩ := h.baseTest
    have cond : Good c.a c.m c.start := by
      apply hl.good_of_start h.alg.mpos
      intro i hi p hp lt matchP
      apply sample_safe (b := 0) h.alg.apos ok hl.toTracks _ hi hp lt
      · simpa using matchP
      · intro j hj
        rw [bit_packed (by decide : 0 < 1)]
        simp only [Nat.zero_add,Nat.div_one,Nat.mod_one,decide_eq_true hj,Bool.true_and]
        cases c.base j <;> decide
    unfold Safe
    rw [h.rateD,h.rateE]
    simpa only [Good,Nat.one_mul] using cond

theorem mini_step (h : c.Mini) (m k : Nat) (good : c.Works m) (hk : (c.H+2)*k ≤ m) :
    c.Works (c.q*m+k) := by
  obtain ⟨pos,u,s,tr,law,ctx,safe⟩ := good
  let P : Plan c.q m k c.H u := plan law tr.per pos h.depth hk
  have := Nat.mul_pos h.alg.qpos pos
  have circ := loop h.toChecked P tr
  refine ⟨by omega,_,_,circ,lawV h.toChecked P law,
    contexts h.toChecked P law h.short,?_⟩
  have first (i p : Nat) (hp : 0 < p) (half : 2*p ≤ c.q*m+k) :
      ¬ Match (read (liftV h.toChecked P s)) i p (c.e*p/c.d+1) := by
    by_cases sm : p < c.cutoff
    · exact shorter h.toChecked P tr h.toNearby ctx i p hp sm
    by_cases mid : p < c.stop
    · exact medium h.toChecked P h.toSeparation tr law safe i p (by omega) mid half
    exact long h.toChecked P law tr safe i p hp (by omega) (by omega) pos
  intro i p hp lt hit
  by_cases half : 2*p ≤ c.q*m+k
  · exact first i p hp half hit
  let v := c.q*m+k-p
  have size := Nat.div_le_div_right (c:=c.d) (Nat.mul_le_mul_left c.e (show v ≤ p by unfold v; omega))
  apply first (i+p) v (by unfold v; omega) (by unfold v; omega)
  intro j hj
  have hh := hit j (by omega)
  rw [show i+p+v+j=i+j+(c.q*m+k) by unfold v; omega]
  unfold Uniform.read
  rw [circ.ret _ 0 (by omega)]
  exact hh.symm

theorem mini_result (h : c.Mini) :
    Intermediate.Upper (c.a+1) (c.d+c.e) c.d := by
  have init := mini_step h _ 0 (mini_init h) (by simp)
  rw [Nat.add_zero] at init
  have big : (c.H+2)*c.q ≤ c.q*c.m := by
    rw [Nat.mul_comm (c.H+2)]
    exact Nat.mul_le_mul_left _ h.count
  obtain ⟨N,all⟩ := Intermediate.cofinite h.alg.qge init.1 big init (mini_step h)
  refine ⟨N,fun m hm => ?_⟩
  obtain ⟨_,u,s,tr,_,_,safe⟩ := all m hm
  let w : Nat → Fin (c.a+1) := fun i => ⟨read s i, Nat.lt_succ_of_le ((tr.bij i).bound _ (Nat.zero_le _))⟩
  refine ⟨w,fun i => Fin.ext (tr.ret i 0 (by omega)),?_⟩
  intro i r p hr hp pr eq
  rw [Nat.add_mul]
  apply Nat.le_of_not_lt
  intro bad
  have hd := Nat.lt_of_lt_of_le h.rate.1 h.rate.2
  have size : c.e*p/c.d < r-p := by
    rw [Nat.div_lt_iff_lt_mul hd,Nat.mul_comm (r-p),Nat.mul_sub]
    omega
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) size
  apply safe i p hp (by omega)
  intro j hj
  exact congrArg Fin.val (eq j (by omega))

end Variable.Table
