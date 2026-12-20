import Intermediate.IGridScheduleSpec

/-!
# Counts of transitions in the individual groups

Each nonconstant ordinary group either misses one step in a power-of-four
period, or takes exactly four steps in each eight-batch token. Group five
alone may pause once at the start of a tile of type II.
-/
namespace IGrid.Scheduling

def pause (a k : Nat) : Bool := decide ((k+3) % 4^a ≠ 0)

def correction (Q : Nat) (specialII : Nat → Bool) (k : Nat) : Bool :=
  !(decide (k%Q=0) && specialII (k/Q))

def packet (v r p : Nat) : Bool :=
  if p=0 then v.testBit (2*r)
  else if p=1 then !(v.testBit (2*r))
  else if p=2 then v.testBit (2*r+1)
  else if p=3 then !(v.testBit (2*r+1))
  else decide (p%2 = 1)

def data {A : Nat} (w : Nat → Fin (4*A+2)) (r k : Nat) : Bool :=
  packet (w (k/8)).val r (k%8)

variable {mask : Nat → Nat → Bool} {j a g A Q : Nat}

theorem all_weight (eq : ∀ k, mask k j = true) (k d : Nat) :
    weight mask j k d = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [weight,eq,ih]

private theorem paused_weight (eq : ∀ k, mask k j = pause a k) (k d : Nat) :
    weight mask j k d + (k+2+d)/4^a = d+(k+2)/4^a := by
  induction d with
  | zero => simp [weight]
  | succ d ih =>
    rw [weight,eq,pause,← Nat.add_assoc,Nat.succ_div,
      show k+2+d+1=k+d+3 by omega]
    by_cases h : (k+d+3)%4^a=0 <;> simp [Nat.dvd_iff_mod_eq_zero,h] <;> omega

theorem guard_weight (eq : ∀ k, mask k j = pause a k) (k r : Nat) :
    weight mask j k (4^a*r) + r = 4^a*r := by
  have t := paused_weight eq k (4^a*r)
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))] at t
  omega

theorem multiple {a : Nat} (ha : 0 < a) : 4^a%4=0 :=
  Nat.mod_eq_zero_of_dvd (show 4^1 ∣ 4^a from Nat.pow_dvd_pow _ ha)

theorem guard_net (eq : ∀ k, mask k j = pause a k) (ha : a < g) (k : Nat) :
    weight mask j k (4^g)%4 = 0 := by
  have h := guard_weight eq k (4^(g-a))
  rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt ha)] at h
  have t₁ := multiple (a:=g-a) (by omega)
  have t₂ := multiple (a:=g) (by omega)
  omega

theorem guard_miss (eq : ∀ k, mask k j = pause a k) (ha : 0 < a)
    (r : Nat) (hr : r%4 ≠ 0) (k : Nat) : weight mask j k (4^a*r)%4 ≠ 0 := by
  have h := guard_weight eq k r
  have t : 4^a*r%4 = 0 := by rw [Nat.mul_mod,multiple ha,Nat.zero_mul,Nat.zero_mod]
  omega

theorem valuation {d : Nat} (pos : 0 < d) (hi : d < 4^g) :
    ∃ a r, a < g ∧ r%4 ≠ 0 ∧ d = 4^a*r := by
  induction g generalizing d with
  | zero => simp at hi;omega
  | succ g ih =>
    by_cases h : d%4=0
    · rw [Nat.pow_succ] at hi
      obtain ⟨a,r,ha,hr,e⟩ := ih (d:=d/4) (by omega) (by omega)
      refine ⟨a+1,r,by omega,hr,?_⟩
      rw [Nat.pow_succ,Nat.mul_comm _ 4,Nat.mul_assoc,← e]
      omega
    exact ⟨0,d,by omega,h,by simp⟩

private theorem weight_add (mask : Nat → Nat → Bool) (j k a b : Nat) :
    weight mask j k (a+b) = weight mask j k a + weight mask j (k+a) b := by
  induction b with
  | zero => simp [weight]
  | succ b ih => rw [← Nat.add_assoc,weight,weight,ih,Nat.add_assoc,Nat.add_assoc k a b]

theorem data_at (w : Nat → Fin (4*A+2)) (r i p : Nat) (hp : p < 8) :
    data w r (8*i+p) = packet (w i).val r p := by
  unfold data
  rw [show (8*i+p)/8=i by omega,show (8*i+p)%8=p by omega]

private theorem data_eight {w : Nat → Fin (4*A+2)} {r : Nat}
    (eq : ∀ k, mask k j = data w r k) (i : Nat) : weight mask j (8*i) 8 = 4 := by
  simp only [weight,eq]
  simp only [data_at w r i 0 (by decide),data_at w r i 1 (by decide),
    data_at w r i 2 (by decide),data_at w r i 3 (by decide),
    data_at w r i 4 (by decide),data_at w r i 5 (by decide),
    data_at w r i 6 (by decide),data_at w r i 7 (by decide)]
  cases h : (w i).val.testBit (2*r) <;> cases g : (w i).val.testBit (2*r+1) <;>
    simp [packet,h,g]

theorem data_net {w : Nat → Fin (4*A+2)} {r : Nat}
    (eq : ∀ k, mask k j = data w r k) (hq : 8 ∣ Q) (i : Nat) :
    weight mask j (i*Q) Q % 4 = 0 := by
  have cnt (k d : Nat) : weight mask j (8*k) (8*d) %4=0 := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Nat.mul_succ,weight_add,← Nat.mul_add,data_eight eq]
      omega
  obtain ⟨d,rfl⟩ := hq
  rw [Nat.mul_left_comm]
  exact cnt _ _

theorem correction_net {specialII : Nat → Bool}
    (eq : ∀ k, mask k j = correction Q specialII k) (hq : 0 < Q) (hm : Q%4=0) (i : Nat) :
    weight mask j (i*Q) Q%4 = if specialII i then 3 else 0 := by
  have cnt (d : Nat) (hd : d < Q) :
      weight mask j (i*Q) (d+1) = d + (if specialII i then 0 else 1) := by
    induction d with
    | zero =>
      rw [weight,eq,correction,Nat.add_zero,Nat.mul_mod_left,Nat.mul_div_cancel _ hq]
      cases specialII i <;> rfl
    | succ d ih =>
      have h : (i*Q+(d+1))%Q ≠ 0 := by
        rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hd]
        omega
      rw [weight,ih (by omega),eq,correction,decide_eq_false h]
      simp only [Bool.false_and,Bool.not_false,ite_true]
      omega
  have e := cnt (Q-1) (by omega)
  rw [show Q-1+1=Q by omega] at e
  rw [e]
  split <;> omega


theorem guard_last (ha : 0 < a) (div : 4^a ∣ Q) (k : Nat) (hk : (k+1)%Q=0) :
    pause a k = true := by
  have p : 4 ≤ 4^a := Nat.pow_le_pow_right (n:=4) (i:=1) (by omega) ha
  have h : (k+1)%4^a=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div (Nat.dvd_of_mod_eq_zero hk))
  rw [pause,show k+3=k+1+2 by omega,← Nat.mod_add_mod,h,Nat.zero_add,
    Nat.mod_eq_of_lt (by omega)]
  decide

theorem correction_last (specialII : Nat → Bool) (hq : 2 ≤ Q) (k : Nat)
    (hk : (k+1)%Q=0) : correction Q specialII k = true := by
  have h : k%Q≠0 := by
    intro e
    rw [← Nat.mod_add_mod,e,Nat.zero_add,Nat.mod_eq_of_lt (by omega)] at hk
    omega
  simp [correction,h]

theorem data_last (w : Nat → Fin (4*A+2)) (r : Nat) (div : 8 ∣ Q)
    (k : Nat) (hk : (k+1)%Q=0) : data w r k = true := by
  have h : (k+1)%8=0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div (Nat.dvd_of_mod_eq_zero hk))
  rw [data,show k%8=7 by omega]
  rfl

theorem guard_periodic (div : 4^a ∣ Q) (J k : Nat) :
    pause a (k+J*Q) = pause a k := by
  obtain ⟨r,rfl⟩ := div
  rw [pause,pause,Nat.add_right_comm k _ 3,Nat.mul_left_comm J,
    Nat.add_mul_mod_self_left]

theorem correction_periodic {specialII : Nat → Bool} {J : Nat} (hq : 0 < Q)
    (h : ∀ i, specialII (i+J)=specialII i) (k : Nat) :
    correction Q specialII (k+J*Q) = correction Q specialII k := by
  rw [correction,correction,Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ hq,h]

theorem data_periodic {w : Nat → Fin (4*A+2)} {T : Nat}
    (h : ∀ i, w (i+T)=w i) (k r : Nat) : data w r (k+8*T) = data w r k := by
  rw [data,data,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide),h]

theorem data_recover {w : Nat → Fin (4*A+2)} {u : Nat} (room : 4*A+2 ≤ 4^u)
    (slots : ∀ r, r < u → ∃ j, ∀ k, mask k j = data w r k)
    (a b : Nat) (eq : ∀ i, i < 8 → mask (8*a+i) = mask (8*b+i)) : w a = w b := by
  have bound (i : Nat) : (w i).val < 2^(2*u) := by
    rw [Nat.pow_mul]
    exact Nat.lt_of_lt_of_le (w i).isLt room
  apply Fin.ext
  rw [← Nat.mod_eq_of_lt (bound a),← Nat.mod_eq_of_lt (bound b)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases hi : i < 2*u
  · obtain ⟨j,hj⟩ := slots (i/2) (by omega)
    have read (p : Nat) (hp : p < 8) : packet (w a).val (i/2) p = packet (w b).val (i/2) p := by
      have t := congrFun (eq p hp) j
      rwa [hj,hj,data_at _ _ _ _ hp,data_at _ _ _ _ hp] at t
    rw [decide_eq_true hi,Bool.true_and,Bool.true_and]
    rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with h|h
    · have x := read 0 (by decide)
      change (w a).val.testBit (2*(i/2)) = (w b).val.testBit (2*(i/2)) at x
      rwa [← h] at x
    · have x := read 2 (by decide)
      change (w a).val.testBit (2*(i/2)+1) = (w b).val.testBit (2*(i/2)+1) at x
      rwa [← h] at x
  simp [hi]

end IGrid.Scheduling
