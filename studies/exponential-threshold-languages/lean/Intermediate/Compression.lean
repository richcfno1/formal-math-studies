import Intermediate.Blocks

namespace Variable.Table
open Uniform

variable {c : Table} {m k : Nat} {u : Bits} (h : c.Checked) (P : Plan c.q m k c.H u)

theorem lawV (base : Law u) : Law (expandV h P) := by
  intro i
  obtain ⟨x,lo,hi⟩ := P.interval h.alg.qpos i
  rw [P.inc] at hi
  let j := i-P.B x
  have hj : j < (P.sym x).len c.q := by unfold j; omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h.law _ (mem (P.sym x))) _
    (mem (P.sym (x+1)))
  have e : ((P.sym x).bit || (P.sym (x+1)).bit) = true := by rw [P.src,P.src]; exact (base x).1
  simp only [e,Bool.not_true,Bool.false_or] at hh
  have loc := List.all_eq_true.mp hh _ (List.mem_range.mpr hj)
  have := h.alg.qge
  rw [show i = P.B x+j by unfold j; omega,Nat.add_assoc,Nat.add_assoc (P.B x) j 2,
    pair h P x j (by omega),pair h P x (j+1) (by omega),pair h P x (j+2) (by omega)]
  rw [Bool.and_eq_true] at loc
  exact ⟨loc.1, by simpa only [Bool.not_eq_true'] using loc.2⟩

/-- A complete block occurring in a valid coded word determines its boundary. -/
theorem recognize (base : Law u) (r : Kind) (i : Nat)
    (he : ∀ j, j < r.len c.q → expandV h P (i+j) = c.bits r j) :
    ∃ x, P.B x = i ∧ P.sym x = r := by
  obtain ⟨x,lo,hi⟩ := P.interval h.alg.qpos i
  rw [P.inc] at hi
  let l := i-P.B x
  have hl : l < (P.sym x).len c.q := by unfold l; omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h.sync _ (mem (P.sym x))) _
    (mem (P.sym (x+1)))
  have e : ((P.sym x).bit || (P.sym (x+1)).bit) = true := by rw [P.src,P.src]; exact (base x).1
  simp only [e,Bool.not_true,Bool.false_or] at hh
  have loc := List.all_eq_true.mp (List.all_eq_true.mp hh _ (List.mem_range.mpr hl)) _ (mem r)
  have eq : c.tag (P.sym x) (P.sym (x+1)) l (r.len c.q) =
      (c.code r &&& low (r.len c.q)) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [tag,Nat.testBit_and,Nat.testBit_shiftRight,bit_low]
    by_cases hj : j < r.len c.q
    · have := Kind.size c.q r
      rw [← pair h P x (l+j) (by omega),← Nat.add_assoc,
          show P.B x+l = i by unfold l; omega,he _ hj]
      rfl
    · simp [hj]
  simp only [eq, beq_self_eq_true,Bool.not_true,Bool.or_false,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at loc
  exact ⟨x,by unfold l at loc; omega,loc.2⟩

theorem unliftV (s : States) {x y : Nat}
    (eq : ∀ z, z ≤ c.a → liftV h P s (P.B x) z = liftV h P s (P.B y) z)
    (j : Nat) (hj : j ≤ c.a) : s x j = s y j := by
  obtain ⟨z,hz,he⟩ := h.alg.ren_perm.onto _ hj
  simpa only [boundary,he] using eq z hz

theorem follow (base : Law u) {x y i p t : Nat}
    (hm : Match (expandV h P) i p t)
    (left : i ≤ P.B x) (st : P.B y = P.B x + p)
    (l : Nat) (fit : P.B (x+l)+1 ≤ i+t) :
    P.B (y+l) = P.B (x+l) + p := by
  induction l with
  | zero => exact st
  | succ l ih =>
    rw [← Nat.add_assoc, P.inc] at fit
    have align := ih (by omega)
    have hx := Nat.le_trans left (P.mono (Nat.le_add_right x l))
    have : ∃ z, P.B z = P.B (y+l) ∧ P.sym z = P.sym (x+l) := by
      apply recognize h P base
      intro j hj
      have eq := hm (P.B (x+l)-i+j) (by omega)
      rw [show i+(P.B (x+l)-i+j) = P.B (x+l)+j by omega,
        show i+p+(P.B (x+l)-i+j) = P.B (y+l)+j by omega,eval h P _ _ hj] at eq
      exact eq.symm
    obtain ⟨z,eb,es⟩ := this
    have ez : z = y+l := by
      by_cases h1 : z < y+l
      · have := P.lt h.alg.qpos h1; omega
      by_cases h2 : y+l < z
      · have := P.lt h.alg.qpos h2; omega
      omega
    subst z
    rw [← Nat.add_assoc, ← Nat.add_assoc x l 1, P.inc, P.inc, es, align]
    omega

private theorem estimate {B : Nat → Nat} {S m q a e d x D p j t : Nat}
    (hm : 0 < m) (ha : 3 ≤ a) (hq : a+10 ≤ q) (he : 0 < e) (hd : e ≤ d)
    (Slo : q*m ≤ S) (up : ∀ r, B r*m ≤ S*r + 2*m)
    (lo : ∀ r, S*r ≤ B r*m + m) (pd : B (x+D) = B x+p)
    (bad : e*p < d*t) (small : d*(j+(a-1)) ≤ e*D) :
    B (x+j) + (q+1) + a + 1 ≤ B x + t := by
  have h1 : B (x+j)*m ≤ B x*m + S*j + 3*m := by
    have h' := up (x+j)
    rw [Nat.mul_add] at h'
    have := lo x
    omega
  have h2 : S*D ≤ p*m + 3*m := by
    have h' := lo (x+D)
    rw [pd,Nat.mul_add,Nat.add_mul] at h'
    have := up x
    omega
  have h3 : S*j + (q*2)*m ≤ S*j + S*(a-1) := by
    apply Nat.add_le_add_left
    rw [Nat.mul_right_comm q 2 m]
    exact Nat.mul_le_mul Slo (by omega)
  have h4 : d*(S*j + S*(a-1)) ≤ e*(S*D) := by
    rw [← Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm e]
    exact Nat.mul_le_mul_left _ small
  have h5 : d*(S*j+(q*2)*m) ≤ d*(t*m+3*m) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ h3)
    apply Nat.le_trans h4
    apply Nat.le_trans (Nat.mul_le_mul_left e h2)
    rw [Nat.mul_add, Nat.mul_add d, ← Nat.mul_assoc e p,← Nat.mul_assoc d t]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_of_lt bad)) (Nat.mul_le_mul_right _ hd)
  have h6 := Nat.le_of_mul_le_mul_left h5 (show 0 < d by omega)
  have hh := Nat.mul_le_mul_right m (show q+1+a+1+6 ≤ q*2 by omega)
  simp only [Nat.add_mul,Nat.one_mul] at hh
  apply Nat.le_of_mul_le_mul_right _ hm
  simp only [Nat.add_mul,Nat.one_mul]
  omega

/-- A strict violation has more than floor(e*p/d) matching letters. -/
def Safe (c : Table) (m : Nat) (s : States) :=
  ∀ i p, 0 < p → p < m → ¬ Match (read s) i p (c.e*p/c.d+1)

def stop (c : Table) := ((c.a+2*c.q+1)*c.d + c.e-1)/c.e

theorem long {s : States} (base : Law u) (tr : Loop c.a m u s)
    (safe : c.Safe m s) (i p : Nat) (hp : 0 < p) (pm : p < c.q*m+k)
    (lg : c.stop ≤ p) (mpos : 0 < m) :
    ¬ Match (read (liftV h P s)) i p (c.e*p/c.d+1) := by
  intro matchL
  have ht := (loop h P tr).toTracks
  have he := h.rate.1
  have hd : 0 < c.d := Nat.lt_of_lt_of_le he h.rate.2
  let t := c.e*p/c.d+1
  have tb : c.e*p < c.d*t := by
    rw [Nat.mul_comm c.d]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have large : c.a+2*c.q+2 ≤ t := by
    have h0 : (c.a+2*c.q+1)*c.d ≤ c.e*p := by
      have h1 := (Nat.div_lt_iff_lt_mul he).mp (Nat.lt_succ_of_le lg)
      rw [Nat.succ_mul p,Nat.mul_comm p] at h1
      omega
    have := (Nat.le_div_iff_mul_le hd).mpr h0
    unfold t; omega
  have hb := ht.equal_bits h.alg.apos matchL (k := t-c.a) (by unfold t; omega)
  obtain ⟨x0,hx0,hx1⟩ := P.interval h.alg.qpos i
  let x := x0+1
  have hx : i < P.B x := hx1
  have near : P.B x ≤ i+(c.q+1) := by
    unfold x
    rw [P.inc]
    have := Kind.size c.q (P.sym x0)
    omega
  have ex : ∃ y, P.B y = P.B x+p ∧ P.sym y = P.sym x := by
    apply recognize h P base
    intro j hj
    have := Kind.size c.q (P.sym x)
    have eq := hb (P.B x-i+j) (by omega)
    rw [show i+(P.B x-i+j) = P.B x+j by omega,
        show i+p+(P.B x-i+j) = P.B x+p+j by omega,eval h P _ _ hj] at eq
    exact eq.symm
  obtain ⟨y,byx,_⟩ := ex
  have lt : x < y := by
    apply Nat.lt_of_not_ge
    intro hy
    have := P.mono hy
    omega
  have lt' : y < x+m := by
    apply Nat.lt_of_not_ge
    intro hy
    have a := P.mono hy
    rw [P.rep] at a
    omega
  let D := y-x
  have pd : P.B (x+D) = P.B x+p := by rwa [show x+D = y by unfold D; omega]
  apply safe x D (by unfold D; omega) (by unfold D; omega)
  intro j hj
  let l := j+1-c.a
  have ha := h.width.1
  have room : P.B (x+l)+1 ≤ i+(t-c.a) := by
    by_cases zero : l = 0
    · rw [zero,show x+0 = x from rfl]; omega
    have hj' : c.d*(l+(c.a-1)) ≤ c.e*D := by
      rw [show l+(c.a-1) = j by unfold l at *; omega,Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp (by omega)
    have calc1 := estimate mpos h.width.1 h.width.2 he h.rate.2
      (Nat.le_add_right (c.q*m) k) P.low P.high pd tb hj'
    omega
  have eq := follow h P base hb (Nat.le_of_lt hx) pd l room
  have lower := Nat.le_trans (Nat.le_of_lt hx) (P.mono (Nat.le_add_right x l))
  have es : ∀ z, z ≤ c.a → liftV h P s (P.B (x+l)) z =
      liftV h P s (P.B (x+D+l)) z := by
    intro z hz
    have ee := ht.equal_states matchL (P.B (x+l)-i) (by change _ ≤ t; omega) z hz
    rwa [show i+(P.B (x+l)-i) = P.B (x+l) by omega,
        show i+p+(P.B (x+l)-i) = P.B (x+D+l) by omega] at ee
  have := h.width.1
  have left : j-l < c.a := by unfold l; omega
  rw [show x+j = x+l+(j-l) by unfold l; omega,show x+D+j = x+D+l+(j-l) by unfold l; omega,
    tr.at_slot _ _ left,tr.at_slot _ _ left]
  exact unliftV h P s es _ (by omega)

end Variable.Table
