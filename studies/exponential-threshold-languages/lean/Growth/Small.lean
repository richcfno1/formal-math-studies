import Growth.Choice
import Intermediate.Medium

/-! Recover the independently chosen tile bits from a prefix of the emitted
letters. This also handles partial prefixes of arbitrary length. -/
namespace Growth.Small
open Variable Uniform Variable.Table
variable {c : Table} {u : Bits} {m k : Nat} {s : States}

theorem return_bit {a : Nat} {v : Bits} (tr : Tracks a v s) (ha : 0 < a) (i : Nat) :
    read s (i+a) = read s i ↔ v i = false := by
  rw [show i+a=i+1+(a-1) by omega,tr.at_slot _ _ (by omega),tr.step _ _ (by omega)]
  simp only [Uniform.read,tau,show a-1+1=a by omega,show a-1<a by omega,Nat.lt_irrefl,ite_false,ite_true]
  cases v i
  · simp
  · simp only [ite_true,Bool.true_eq_false,iff_false]
    intro e
    have := (tr.bij i).inj a 0 (by omega) (by omega) e
    omega

theorem decode {a N : Nat} {v w : Bits} {f g : States}
    (tf : Tracks a v f) (tg : Tracks a w g) (ha : 0 < a)
    (eq : ∀ i, i < N → read f i = read g i)
    (i : Nat) (hi : i+a < N) : v i = w i := by
  have iff : v i = false ↔ w i = false := by
    rw [← return_bit tf ha,← return_bit tg ha,eq _ hi,eq i (by omega)]
  cases hv : v i <;> cases hw : w i <;> simp [hv,hw] at iff ⊢

theorem end_le (P : Plan c.q m k c.H u) (x : Nat) : P.B x ≤ (c.q+1)*x := by
  induction x with
  | zero => simp [P.start]
  | succ x ih =>
    have := Kind.size c.q (P.sym x)
    rw [P.inc,Nat.mul_succ]
    omega

theorem same_boundaries {N : Nat} (h : c.Checked)
    (P Q : Plan c.q m k c.H u) (law : Law u) (tr : Loop c.a m u s)
    (eq : ∀ i, i < N → read (liftV h P s) i = read (liftV h Q s) i)
    (x : Nat) (hx : (c.q+1)*x+c.a ≤ N) : P.B x = Q.B x := by
  induction x with
  | zero => rw [P.start,Q.start]
  | succ x ih =>
    rw [Nat.mul_succ] at hx
    have ep := ih (by omega)
    have sym : Q.sym x = P.sym x := by
      obtain ⟨y,ey,sy⟩ : ∃ y, Q.B y = P.B x ∧ Q.sym y = P.sym x := by
        apply recognize h Q law
        intro j hj
        have := end_le (c:=c) P x
        have := Kind.size c.q (P.sym x)
        rw [← decode (loop h P tr).toTracks (loop h Q tr).toTracks h.alg.apos eq _ (by omega)]
        exact eval h P x j hj
      have ye := Q.unique h.alg.qpos (x:=y) (i:=P.B x) (by omega)
        (by rw [← ey]; exact Q.lt h.alg.qpos (by omega))
      have xe := Q.unique h.alg.qpos (x:=x) (i:=P.B x) (by omega)
        (by rw [ep]; exact Q.lt h.alg.qpos (by omega))
      rwa [← ye,xe] at sy
    rw [P.inc,Q.inc,sym,ep]

def Universal (h : c.Checked) : Prop :=
  ∀ {m k : Nat} {u : Bits} {s : States}, 0 < m → Loop c.a m u s → Law u →
    c.GoodContext u → c.Safe m s → ∀ P : Plan c.q m k c.H u,
      c.Safe (c.q*m+k) (liftV h P s)

theorem local_step (h : c.Ready) : Universal h.toChecked := by
  intro m k u s pos tr law ctx safe P i p hp lt
  by_cases sm : p < c.stop
  · exact shortV h.toChecked P tr h.toLocal ctx i p hp sm
  exact long h.toChecked P law tr safe i p hp lt (by omega) pos

theorem nearby_step (h : c.Mini) : Universal h.toChecked := by
  intro m k u s pos tr law ctx safe P
  have circ := loop h.toChecked P tr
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

theorem usable (h : c.Checked) (hd : c.d = c.a) (he : c.e = 1)
    (steps : Universal h) (all : ∃ N, ∀ m, N ≤ m → c.Works m) : Exponential (c.a+1) := by
  let T := c.H+5
  have ht : 6 ≤ T := by unfold T; have := h.depth; omega
  let D := (c.q+1)*T+c.a
  have ha := h.alg.apos
  apply exponential (D:=D) (by unfold D; omega)
  intro N b enough
  obtain ⟨R,ready⟩ := all
  let K := R+N+b+1
  have ok : K ≤ T*K := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨pos,u,s,tr,law,ctx,safe⟩ := ready (T*K) (by unfold K at *; omega)
  let P := fun z => Choice.encode c.q z h.depth (show c.H+5 ≤ T by omega) law tr.per
  let f := fun z i => (⟨read (liftV h (P z) s) i,
    Nat.lt_succ_of_le (((loop h (P z) tr).bij i).bound _ (Nat.zero_le _))⟩ : Fin (c.a+1))
  refine ⟨f,?_,?_⟩
  · intro z i r p bound hp pr eq
    unfold endpoint
    rw [Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]
    apply Nat.le_of_not_lt
    intro bad
    have size : p / c.a < r-p := by
      rw [Nat.div_lt_iff_lt_mul ha,Nat.mul_comm (r-p),Nat.mul_sub]
      omega
    have passed := steps pos tr law ctx safe (P z)
    apply passed i p hp (by unfold K; omega)
    intro j hj
    rw [hd,he,Nat.one_mul] at hj
    exact congrArg Fin.val (eq j (by omega))
  · intro z w eq j hj
    have seen (i : Nat) (lt : i < N) : read (liftV h (P z) s) i = read (liftV h (P w) s) i :=
      congrArg Fin.val (eq i lt)
    let x := T*j+(T-3)
    have fit : (c.q+1)*x + c.a ≤ N := by
      have less := Nat.mul_le_mul_left T (show j+1 ≤ b from hj)
      rw [Nat.mul_succ] at less
      have lx := Nat.mul_le_mul_left (c.q+1) (show x ≤ T*b by unfold x; omega)
      have lim := Nat.le_mul_of_pos_right c.a (show 0 < b by omega)
      unfold D at enough
      rw [Nat.add_mul,Nat.mul_assoc] at enough
      omega
    have same := same_boundaries h (P z) (P w) law tr seen x fit
    have jb : j < K := by unfold K; omega
    change c.q*x + Choice.count z K T u x = c.q*x + Choice.count w K T u x at same
    rw [Choice.reveal z u ht j jb,Choice.reveal w u ht j jb] at same
    cases hz : z j <;> cases hw : w j <;> simp [hz,hw] at same ⊢

theorem small (h : c.Ready) (hd : c.d = c.a) (he : c.e = 1) : Exponential (c.a+1) := by
  have init := step h _ 0 (initial h) (by simp)
  rw [Nat.add_zero] at init
  have big : (c.H+2)*c.q ≤ c.q*(c.q*c.m) := by
    rw [Nat.mul_comm (c.H+2)]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_left c.q (show 2 ≤ c.m from h.count)
    have := h.short
    have := h.alg.qge
    omega
  exact usable h.toChecked hd he (local_step h)
    (Intermediate.cofinite h.alg.qge init.1 big init (step h))

theorem middle (h : c.Mini) : Exponential (c.a+1) := by
  have init := mini_step h _ 0 (mini_init h) (by simp)
  rw [Nat.add_zero] at init
  have big : (c.H+2)*c.q ≤ c.q*c.m := by
    rw [Nat.mul_comm (c.H+2)]
    exact Nat.mul_le_mul_left _ h.count
  exact usable h.toChecked h.rateD h.rateE (nearby_step h)
    (Intermediate.cofinite h.alg.qge init.1 big init (mini_step h))

end Growth.Small
