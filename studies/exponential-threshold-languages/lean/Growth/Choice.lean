import Growth.Statement
import Intermediate.Plan

/-! Each tile of T parent bits has one of two threshold positions.
We move the resulting change of the counter to a zero of the parent.
The counter stays within the bounds in Variable.Plan. -/
namespace Growth.Choice
open Variable Uniform
variable {T K H : Nat} {u : Bits}

def bump (z : Input) (K T a : Nat) := if z (a/T%K) then 3 else 0
def meter (z : Input) (K T a : Nat) := (a+bump z K T a)/T
def count (z : Input) (K T : Nat) (u : Bits) (i : Nat) := meter z K T (Variable.next u i)
def tag (z : Input) (K T : Nat) (u : Bits) (i : Nat) : Kind :=
  if u i then .one
  else if count z K T u i < count z K T u (i+1) then .extra else .zero

theorem near (u : Bits) (i : Nat) : i ≤ Variable.next u i ∧ Variable.next u i ≤ i+2 := by
  unfold Variable.next
  split <;> first | omega | split <;> omega

theorem moves (law : Law u) (i : Nat) :
    Variable.next u i ≤ Variable.next u (i+1) ∧
      (u i = true → Variable.next u i = Variable.next u (i+1)) := by
  have e := (law i).2
  unfold Variable.next
  cases hi : u i <;> cases hj : u (i+1) <;> cases hk : u (i+2) <;>
    simp [hi,hj,hk] at e ⊢ <;> omega

theorem small (z : Input) (K T a : Nat) : bump z K T a ≤ 3 := by
  unfold bump; split <;> omega

theorem increasing (z : Input) (K : Nat) (hT : 5 ≤ T) {a b : Nat} (h : a ≤ b) :
    meter z K T a ≤ meter z K T b := by
  unfold meter
  by_cases he : a/T = b/T
  · apply Nat.div_le_div_right
    unfold bump
    rw [he]
    omega
  have step := Nat.div_le_div_right (c:=T) h
  have hb := Nat.div_le_div_right (c:=T) (Nat.le_add_right b (bump z K T b))
  have ha := Nat.div_le_div_right (c:=T) (show a+bump z K T a ≤ a+T by
    have := small z K T a; omega)
  rw [Nat.add_div_right _ (by omega)] at ha
  omega

theorem count_mono (z : Input) (K : Nat) (hT : 5 ≤ T) (law : Law u) {i j : Nat} (h : i ≤ j) :
    count z K T u i ≤ count z K T u j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih (increasing z K hT (moves law j).1)

theorem sparse (z : Input) (K : Nat) (hT : H+5 ≤ T) (u : Bits) (i j : Nat)
    (limit : j ≤ i+H) : count z K T u j ≤ count z K T u i + 1 := by
  have := near u i
  have := near u j
  have := small z K T (Variable.next u j)
  have le := Nat.div_le_div_right (c:=T) (show
      Variable.next u j + bump z K T (Variable.next u j) ≤
      Variable.next u i + bump z K T (Variable.next u i) + T by omega)
  rw [Nat.add_div_right _ (by omega)] at le
  exact le

theorem periodic (z : Input) (hT : 0 < T) (per : ∀ i, u (i+T*K) = u i) (i : Nat) :
    count z K T u (i+T*K) = count z K T u i + K := by
  have ne : Variable.next u (i+T*K) = Variable.next u i + T*K := by
    unfold Variable.next
    rw [per,show i+T*K+1=i+1+T*K by omega,per]
    split <;> first | omega | split <;> omega
  unfold count meter bump
  rw [ne,Nat.add_mul_div_left _ _ hT,Nat.add_mod_right]
  rw [Nat.add_right_comm _ (T*K),Nat.add_mul_div_left _ _ hT]

def encode (q : Nat) (z : Input) (hH : 0 < H) (hT : H+5 ≤ T)
    (law : Law u) (per : ∀ i, u (i+T*K) = u i) : Plan q (T*K) K H u := by
  have tpos : 0 < T := by omega
  have five : 5 ≤ T := by omega
  refine ⟨tag z K T u, fun i => q*i + count z K T u i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have := near u 0
    have := small z K T (Variable.next u 0)
    simp [count,meter,Nat.div_eq_of_lt
      (show Variable.next u 0 + bump z K T (Variable.next u 0) < T by omega)]
  · intro i
    unfold tag
    cases e : u i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      first | rfl | split <;> rfl
  · intro i
    have h := count_mono z K five law (show i ≤ i+1 by omega)
    have h' := sparse z K hT u i (i+1) (by omega)
    rw [Nat.mul_succ]
    unfold tag
    split
    · rename_i hi
      have : count z K T u i = count z K T u (i+1) := by
        unfold count; rw [(moves law i).2 hi]
      simp only [Kind.len]; omega
    · split <;> simp only [Kind.len] <;> omega
  · intro i
    rw [Nat.mul_add,periodic z tpos per]
    omega
  · intro i
    unfold tag
    rw [per,show i+T*K+1=i+1+T*K by omega,periodic z tpos per,periodic z tpos per]
    simp
  · intro i j lt near e f
    have h := count_mono z K five law (show i+1 ≤ j by omega)
    have h' := sparse z K hT u i (j+1) (by omega)
    have rises (a : Nat) (ha : tag z K T u a = Kind.extra) :
        count z K T u a < count z K T u (a+1) := by
      unfold tag at ha
      split at ha
      · contradiction
      split at ha <;> first | assumption | contradiction
    have := rises i e
    have := rises j f
    omega
  · intro i
    have hi : count z K T u i * T ≤ i+2*T := by
      have := near u i
      have := small z K T (Variable.next u i)
      exact Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)
    have a := Nat.mul_le_mul_right K hi
    rw [Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc (count z K T u i),Nat.mul_comm i K] at a
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_right_comm q i]
    omega
  · intro i
    have lo : i ≤ count z K T u i * T + T := by
      have := near u i
      let x := Variable.next u i + bump z K T (Variable.next u i)
      have := Nat.mod_lt x tpos
      have := Nat.div_add_mod x T
      rw [Nat.mul_comm T] at this
      change i ≤ x/T*T+T
      unfold x at *
      omega
    have a := Nat.mul_le_mul_right K lo
    rw [Nat.add_mul,Nat.mul_assoc (count z K T u i),Nat.mul_comm i K] at a
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_right_comm q i]
    omega

/-- The boundary three places before a tile ends reveals its bit. -/
theorem reveal (z : Input) (u : Bits) (ht : 6 ≤ T) (j : Nat) (hj : j < K) :
    count z K T u (T*j + (T-3)) = j + (z j).toNat := by
  let a := Variable.next u (T*j+(T-3))
  have h : T*j+(T-3) ≤ a ∧ a ≤ T*j+(T-3)+2 := near _ _
  have d : a/T = j := by
    rw [show a = (a-T*j)+T*j by omega,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (show a-T*j < T by omega),Nat.zero_add]
  change (a + (if z (a/T%K) then 3 else 0))/T = _
  rw [d,Nat.mod_eq_of_lt hj]
  cases e : z j
  · simpa using d
  · change (a+3)/T = j+1
    rw [show a+3 = (a+3 - T*(j+1)) + T*(j+1) by rw [Nat.mul_succ]; omega,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt
        (show a+3 - T*(j+1) < T by rw [Nat.mul_succ]; omega),Nat.zero_add]

end Growth.Choice
