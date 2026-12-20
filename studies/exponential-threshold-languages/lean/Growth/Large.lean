import Growth.Statement
import Circular.GridClock
import Circular.GridUpper

/-! Two spare groups of columns. The penultimate phase always advances.
The final phase can advance at either step in every pair of batches. -/
namespace Growth.Large
open Grid

variable {m A K h : Nat}

def payload (K : Nat) (z : Input) (k : Nat) : Nat :=
  (k/2 + if k%2 = 0 then 0 else (z (k%K/2)).toNat)%4

theorem bit_bound (z : Bool) : z.toNat ≤ 1 := by cases z <;> decide

theorem payload_step (K : Nat) (z : Input) (k : Nat) :
    payload K z (k+1) = payload K z k ∨ payload K z (k+1) = (payload K z k + 1)%4 := by
  have := bit_bound (z (k%K/2))
  have := bit_bound (z ((k+1)%K/2))
  unfold payload
  split <;> split <;> omega

theorem payload_repeats (div : K%8 = 0) (z : Input) (k : Nat) :
    payload K z (k+K) = payload K z k := by
  unfold payload
  rw [Nat.add_mod_right,show (k+K)%2 = k%2 by omega]
  omega

def extend (g : Clock m A K) (div : K%8 = 0) (z : Input) : Clock (m+2) A K where
  c k t := if t < m then g.c k t else if t = m then k%4 else payload K z k
  per k t _ := by
    split
    · exact g.per _ _ (by omega)
    · split
      · omega
      · exact payload_repeats div z k
  small k t _ := by
    split
    · exact g.small _ _ (by omega)
    · unfold payload
      split <;> omega
  step k t _ := by
    split
    · exact g.step _ _ (by omega)
    · split
      · right; omega
      · exact payload_step K z k
  first k := by
    split
    · exact g.first k
    · rw [ite_eq_left (by omega)]
  next k t ht := by
    by_cases small : t+1 < m
    · rw [ite_eq_left (show t < m by omega),ite_eq_left (show t < m by omega),
          ite_eq_left small,ite_eq_left small]
      exact g.next k t small
    by_cases eq : t+1 = m
    · right
      rw [ite_eq_right small,ite_eq_right small,ite_eq_left eq,ite_eq_left eq]
      omega
    left
    rw [ite_eq_right (show ¬t < m by omega),ite_eq_right (show ¬t < m by omega),
      ite_eq_left (show t = m by omega),ite_eq_left (show t = m by omega)]
    omega
  avoid k d pos lt eq := by
    apply g.avoid k d pos lt
    intro i hi t ht
    simpa only [ht,ite_true] using eq i hi t (by omega)

def addr (A h m k : Nat) := A-1-(6*(m+1)+3)+A*(h*k)

theorem read (g : Clock m A K) (div : K%8 = 0) (sh : Shape (m+2) A h)
    (z : Input) (k : Nat) :
    (letter (extend g div z) h (addr A h m k)).val = 6*(m+1)+2+(1+payload K z k)%4 := by
  have := sh.low
  have := sh.left
  let x := 6*(m+1)+3
  have hc : A-1-addr A h m k % A = x := by
    unfold addr x
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    omega
  have hk : addr A h m k / A / h = k := by
    unfold addr
    rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (show A-1-(6*(m+1)+3) < A by omega),Nat.zero_add,
      Nat.mul_div_cancel_left _ (by omega)]
  change min (word _ _ _) _ = _
  unfold word color
  rw [hk,hc,slot_odd (show x%2=1 by unfold x; omega)]
  have hz : zone (m+2) x := by unfold zone x; omega
  have hr : rank x = 1 := by unfold rank x; split <;> omega
  rw [mark,ite_eq_left hz,hr,show x/6=m+1 by unfold x; omega]
  simp only [extend,Nat.not_lt.mpr (show m ≤ m+1 by omega),Nat.succ_ne_self,ite_false]
  omega

theorem scheme (g : Clock m A K) (div : K%8 = 0) (sh : Shape (m+2) A h)
    (N b : Nat) (room : N ≤ K) (enough : 2*(A*h)*b ≤ N) :
    ∃ f : Input → Nat → Fin (A+1),
      (∀ z i r p, i+r ≤ N → 0 < p → p ≤ r →
        (∀ j, j+p < r → f z (i+j) = f z (i+p+j)) → endpoint (A+1) r p) ∧
      ∀ z w, (∀ i, i < N → f z i = f w i) → ∀ j, j < b → z j = w j := by
  have := sh.low
  have := sh.left
  have ah : 0 < A*h := Nat.mul_pos (by omega) (by omega)
  have le : N ≤ A*(h*K) := by
    rw [← Nat.mul_assoc]
    exact Nat.le_trans room (Nat.le_mul_of_pos_left _ ah)
  refine ⟨fun z => letter (extend g div z) h,?_,?_⟩
  · intro z i r p bound hp pr eq
    exact atClock _ sh i r p (by omega) hp pr eq
  intro z w eq j hj
  have jb : 2*j+1 < K := by
    have := Nat.le_mul_of_pos_left b ah
    rw [Nat.mul_assoc] at enough
    omega
  have lt : addr A h m (2*j+1) < N := by
    have more := Nat.mul_le_mul_left (A*h) (show 2*j+1+1 ≤ 2*b by omega)
    rw [Nat.mul_succ,Nat.mul_left_comm (A*h) 2] at more
    have := Nat.le_mul_of_pos_right A (show 0 < h by omega)
    unfold addr
    rw [← Nat.mul_assoc A h]
    rw [Nat.mul_assoc 2] at enough
    omega
  have hEq := congrArg Fin.val (eq _ lt)
  change (letter (extend g div z) h _).val = (letter (extend g div w) h _).val at hEq
  rw [read g div sh,read g div sh] at hEq
  unfold payload at hEq
  rw [ite_eq_right (show (2*j+1)%2 ≠ 0 by omega),ite_eq_right (show (2*j+1)%2 ≠ 0 by omega),
      Nat.mod_eq_of_lt jb, show (2*j+1)/2=j by omega] at hEq
  cases e : z j <;> cases e' : w j <;> simp [e,e'] at hEq ⊢ <;> omega

theorem large (n : Nat) (hn : 45 ≤ n) : Exponential n := by
  let A := n-1
  let h := n/2+1
  let u := (n-3)/6 - 6
  have hu : 0 < u := by unfold u; omega
  have sh : Shape (u+4+2) A h := by unfold A h u; constructor <;> omega
  have apos : 0 < A := by unfold A; omega
  have hh : 0 < h := by unfold h; omega
  rw [show n = A+1 by unfold A; omega]
  apply exponential (D:=2*(A*h)) (Nat.mul_pos (by decide) (Nat.mul_pos apos hh))
  intro N b enough
  let K := 4*radix u*9^N
  have room : N ≤ K := by
    have : 0 < radix u := Nat.pow_pos (by decide : 0 < 4)
    exact Nat.le_trans (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 9)))
      (Nat.le_mul_of_pos_left _ (show 0 < 4*radix u by omega))
  have div : K%8 = 0 := by
    have d : 8 ∣ radix u := Nat.dvd_trans (show 8 ∣ 4^2 by decide)
      (Nat.pow_dvd_pow 4 (show 2 ≤ u+3 by omega))
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd d 4) _)
  let g := makeClock u N A apos (by have := sh.high; rw [ite_eq_right (by omega)]; omega)
  exact scheme g div sh N b room enough

end Growth.Large
