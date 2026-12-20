import Intermediate.Local
import Intermediate.Lengths
import Intermediate.Threshold

namespace Variable.Table
open Uniform

def initBits (c : Table) := c.pack c.base (3*c.m)

def startCheck (c : Table) (ps : List Plane) :=
  (Sheet.mk c.initBits (c.q*(3*c.m)) (low (c.q*c.m)) ps).valid c.a c.d c.e (c.q*c.m)

structure Ready (c : Table) : Prop extends c.Checked, c.Local where
  seed : Config.avoids c.base c.m = true
  noTriple : (List.range c.m).all (fun j => !(c.base j && c.base (j+1) && c.base (j+2))) = true
  count : 2 ≤ c.m
  first : ∃ ps, c.startCheck ps = true

def Works (c : Table) (m : Nat) := 0 < m ∧ ∃ (u : Bits) (s : States),
  Loop c.a m u s ∧ Law u ∧ c.GoodContext u ∧ c.Safe m s

variable {c : Table}

theorem initial (h : c.Ready) : c.Works (c.q*c.m) := by
  have hl := Config.lift_loop h.alg (Config.base_loop h.alg)
  have hc (x : Nat) : (c.base x || c.base (x+1)) = true := by
    have he := List.all_eq_true.mp h.seed (x%c.m) (List.mem_range.mpr (Nat.mod_lt x h.alg.mpos))
    simpa [Config.base,Nat.mod_add_mod] using he
  let K := fun i => if c.base i then Kind.one else Kind.zero
  have kel (x : Nat) : (K x).bit = c.base x ∧ (K x).len c.q = c.q ∧
      c.code (K x) = c.word (c.base x) := by
    unfold K
    cases c.base x <;> exact ⟨rfl,rfl,rfl⟩
  let P : Plan c.q c.m 0 c.H c.base := {
    sym := K
    B := fun x => c.q*x
    start := Nat.mul_zero _
    src := fun x => (kel x).1
    inc := fun x => by rw [(kel x).2.1,Nat.mul_succ]
    per := fun i => by simp [K,Config.base]; rfl
    rep := fun i => by simp [Nat.mul_add]
    sep := fun i _ _ _ e => by unfold K at e; split at e <;> contradiction
    low := fun i => by rw [Nat.add_zero,Nat.mul_right_comm c.q i]; omega
    high := fun i => by rw [Nat.add_zero,Nat.mul_right_comm c.q i]; omega }
  have ident : expandV h.toChecked P = c.expand c.base := by
    funext i
    have lt := Nat.mod_lt i h.alg.qpos
    have eq := eval h.toChecked P (i/c.q) (i%c.q)
      (by change _ < (K _).len _; rw [(kel _).2.1]; exact lt)
    change expandV _ _ (c.q*(i/c.q)+i%c.q) = (c.code (K (i/c.q))).testBit _ at eq
    rw [Nat.div_add_mod,(kel _).2.2] at eq
    exact eq
  have law0 : Law c.base := by
    intro i
    refine ⟨hc i,?_⟩
    have ht : (List.range c.m).all (fun j => !(c.base j && c.base (j+1) && c.base (j+2))) =
        true := h.noTriple
    have he := List.all_eq_true.mp ht (i%c.m) (List.mem_range.mpr (Nat.mod_lt i h.alg.mpos))
    simpa only [Config.base,Nat.mod_mod,Nat.mod_add_mod,Bool.not_eq_true'] using he
  have pos := Nat.mul_pos h.alg.qpos h.alg.mpos
  refine ⟨pos,_,_,hl,ident ▸ lawV h.toChecked P law0,
    ident ▸ contexts h.toChecked P law0 h.short,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases sm : i < c.q*c.m
    · intro p hp lt
      obtain ⟨ps,psok⟩ := h.first
      let z := Sheet.mk c.initBits (c.q*(3*c.m)) (low (c.q*c.m)) ps
      have bits : ∀ j, j < c.q*(3*c.m) → c.expand c.base (0+j) =
          (z.bits >>> 0).testBit j := by
        intro j hj
        simp only [z,initBits,Nat.shiftRight_zero,Nat.zero_add]
        exact (Config.pack_at h.alg c.base _ _ hj).symm
      have act : z.mask.testBit (0+i) = true := by simp [z,bit_low,sm]
      have cover : i+p+c.e*p/c.d ≤ c.q*(3*c.m) := by
        have le : c.e*p/c.d ≤ p := by
          have hd := Nat.lt_of_lt_of_le h.rate.1 h.rate.2
          apply Nat.le_of_lt_succ
          rw [Nat.div_lt_iff_lt_mul hd,Nat.succ_mul,Nat.mul_comm p]
          have := Nat.mul_le_mul_right p h.rate.2
          omega
        rw [Nat.mul_left_comm]
        omega
      simpa using Sheet.safe h.alg.apos (z:=z) psok (by simp [z]) hl.toTracks bits p hp lt cover act
    intro p hp lt hm
    apply ih (i-c.q*c.m) (by omega) p hp lt
    intro j hj
    have eq := hm j hj
    unfold Uniform.read at eq ⊢
    rw [show i+j = i-c.q*c.m+j+c.q*c.m by omega,
      show i+p+j = i-c.q*c.m+p+j+c.q*c.m by omega,hl.ret _ 0 (by omega),hl.ret _ 0 (by omega)] at eq
    exact eq

theorem step (h : c.Ready) (m k : Nat) (good : c.Works m) (hk : (c.H+2)*k ≤ m) :
    c.Works (c.q*m+k) := by
  obtain ⟨pos,u,s,tr,law,ctx,safe⟩ := good
  let P : Plan c.q m k c.H u := plan law tr.per pos h.depth hk
  have := Nat.mul_pos h.alg.qpos pos
  refine ⟨by omega,_,_,loop h.toChecked P tr,lawV h.toChecked P law,
    contexts h.toChecked P law h.short,?_⟩
  intro i p hp lt
  by_cases sm : p < c.stop
  · exact shortV h.toChecked P tr h.toLocal ctx i p hp sm
  exact long h.toChecked P law tr safe i p hp lt (by omega) pos

theorem result (h : c.Ready) :
    Intermediate.Upper (c.a+1) (c.d+c.e) c.d := by
  have init := step h _ 0 (initial h) (by simp)
  rw [Nat.add_zero] at init
  have b1 := h.alg.qge
  have big : (c.H+2)*c.q ≤ c.q*(c.q*c.m) := by
    rw [Nat.mul_comm (c.H+2)]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_left c.q (show 2 ≤ c.m from h.count)
    have := h.short
    omega
  obtain ⟨N,all⟩ := Intermediate.cofinite h.alg.qge init.1 big init (step h)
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
