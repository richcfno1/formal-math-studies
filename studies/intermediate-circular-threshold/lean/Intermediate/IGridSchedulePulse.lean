import Intermediate.IGridScheduleMiniSpec
import Intermediate.IGridScheduleCount

/-! Counts for the smaller grids. The highest level, group 5, also
implements the type II correction. It is queried only for one or two
periods of its pulse train. An extra pause cannot bring the count back
to zero modulo four in either case. -/
namespace IGrid.Slim

def pulse (p c k : Nat) := decide ((k+1+c)%p ≠ 0)

def fused (R : Nat) (ii : Nat → Bool) (k : Nat) :=
  pulse R 16 k && (pulse (4*R) 32 k || !(ii (k/(4*R))))

variable {mask : Nat → Nat → Bool} {j c p d R : Nat} {ii : Nat → Bool}

private theorem pulse_step (p c k : Nat) :
    (if pulse p c k then 1 else 0) + (k+1+c)/p = 1+(k+c)/p := by
  rw [pulse,show k+1+c=k+c+1 by omega,Nat.succ_div]
  by_cases h : (k+c+1)%p=0 <;> simp [Nat.dvd_iff_mod_eq_zero,h] <;> omega

private theorem pulse_count (eq : ∀ k, mask k j = pulse p c k) (k d : Nat) :
    weight mask j k d + (k+d+c)/p = d+(k+c)/p := by
  induction d with
  | zero => simp [weight]
  | succ d ih =>
    rw [weight,eq,← Nat.add_assoc k d 1]
    have h := pulse_step p c (k+d)
    omega

theorem pulse_full (eq : ∀ k, mask k j = pulse p c k) (k : Nat)
    (hp : 0 < p) (fit : d%p=0) : weight mask j k d + d/p = d := by
  have e := pulse_count eq k d
  rw [Nat.add_right_comm k d c] at e
  have h : (k+c+d)/p = (k+c)/p + d/p := by
    conv => lhs; rw [← Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero fit)]
    rw [Nat.add_mul_div_right _ _ hp]
  omega

theorem pulse_miss (eq : ∀ k, mask k j = pulse p c k)
    (hp : 0 < p) (fit : d%p=0) (zero : d%4=0) (bad : d/p%4 ≠ 0) (k : Nat) :
    weight mask j k d%4 ≠ 0 := by
  have h := pulse_full eq k hp fit
  omega

theorem pulse_periodic {Q : Nat} (fit : p ∣ Q) (J k : Nat) :
    pulse p c (k+J*Q) = pulse p c k := by
  obtain ⟨r,rfl⟩ := fit
  rw [pulse,pulse,show k+J*(p*r)+1+c=k+1+c+J*(p*r) by omega,
    Nat.mul_left_comm J,Nat.add_mul_mod_self_left]

theorem fused_periodic {J : Nat} (hr : 0 < R) (p : ∀ i, ii (i+J)=ii i) (k : Nat) :
    fused R ii (k+J*(4*R)) = fused R ii k := by
  rw [fused,fused,pulse_periodic (Nat.dvd_mul_left R 4),pulse_periodic (Nat.dvd_refl _),
    Nat.add_mul_div_right _ _ (by omega),p]

private theorem disjoint (hr : R=1024 ∨ R=4096) (k : Nat)
    (h : pulse R 16 k = false) : pulse (4*R) 32 k = true := by
  simp only [pulse,decide_eq_false_iff_not,ne_eq,Classical.not_not,decide_eq_true_eq] at h ⊢
  rcases hr with rfl|rfl <;> omega

private theorem fused_step (hr : R=1024 ∨ R=4096) (ii : Nat → Bool) (k : Nat) :
    (if fused R ii k then 1 else 0) + (k+1+16)/R +
        (if ii (k/(4*R)) then (k+1+32)/(4*R) else 0) =
      1 + (k+16)/R + (if ii (k/(4*R)) then (k+32)/(4*R) else 0) := by
  have h := pulse_step R 16 k
  have t := pulse_step (4*R) 32 k
  unfold fused
  cases e : ii (k/(4*R)) with
  | false => simpa using h
  | true =>
    cases g : pulse R 16 k with
    | false =>
      have a := disjoint hr _ g
      simp only [g,a,Bool.false_and,Bool.false_eq_true,ite_false,ite_true] at *
      omega
    | true =>
      simp only [g,Bool.not_true,Bool.or_false,Bool.true_and,ite_true] at *
      omega

private theorem fused_bounds (hr : R=1024 ∨ R=4096) (eq : ∀ k, mask k j = fused R ii k)
    (k d : Nat) :
    weight mask j k d + (k+d+16)/R ≤ d+(k+16)/R ∧
    d+(k+16)/R+(k+32)/(4*R) ≤ weight mask j k d + (k+d+16)/R+(k+d+32)/(4*R) := by
  induction d with
  | zero => simp [weight]
  | succ d ih =>
    have h := fused_step hr ii (k+d)
    rw [weight,eq,← Nat.add_assoc k d 1]
    have t := Nat.div_le_div_right (show k+d+32 ≤ k+d+1+32 by omega) (c:=4*R)
    cases e : ii ((k+d)/(4*R)) <;> simp only [e,Bool.false_eq_true,ite_false,ite_true] at h <;> omega

theorem fused_miss (hr : R=1024 ∨ R=4096) (eq : ∀ k, mask k j = fused R ii k)
    (hd : d=R ∨ d=2*R) (k : Nat) : weight mask j k d%4 ≠ 0 := by
  have h := fused_bounds hr eq k d
  rcases hr with rfl|rfl <;> rcases hd with rfl|rfl <;> omega

theorem fused_net (hr : R=1024 ∨ R=4096) (eq : ∀ k, mask k j = fused R ii k) (i : Nat) :
    weight mask j (i*(4*R)) (4*R)%4 = if ii i then 3 else 0 := by
  have rp : 0<R := by omega
  let k := i*(4*R)
  have h (d : Nat) (hd : d ≤ 4*R) :
      weight mask j k d + (k+d+16)/R + (if ii i then (k+d+32)/(4*R) else 0) =
      d+(k+16)/R + (if ii i then (k+32)/(4*R) else 0) := by
    induction d with
    | zero => simp [weight]
    | succ d ih =>
      have f := fused_step hr ii (k+d)
      have b : (k+d)/(4*R)=i := by
        unfold k
        rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt (by omega),
          Nat.zero_add]
      rw [b] at f
      rw [weight,eq,← Nat.add_assoc k d 1]
      have := ih (by omega)
      omega
  have t := h (4*R) (Nat.le_refl _)
  change weight mask j k (4*R)%4 = _
  rcases hr with rfl|rfl <;> split at t <;> simp_all only [Bool.false_eq_true,ite_true,ite_false] <;> omega

end IGrid.Slim
