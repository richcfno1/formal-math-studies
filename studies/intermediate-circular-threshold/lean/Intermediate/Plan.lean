import Circular.Uniform.Long

namespace Variable
open Uniform

inductive Kind where
  | zero | one | extra
  deriving DecidableEq, Repr

def Kind.bit : Kind → Bool
  | .one => true
  | _ => false

def Kind.len (q : Nat) : Kind → Nat
  | .extra => q+1
  | _ => q

theorem Kind.size (q : Nat) (b : Kind) : q ≤ b.len q ∧ b.len q ≤ q+1 := by
  cases b <;> simp [Kind.len]

def Law (u : Bits) := ∀ i : Nat,
  (u i || u (i+1)) = true ∧ (u i && u (i+1) && u (i+2)) = false

/-- The marker at i is moved to the next occurrence of zero. -/
def next (u : Bits) (i : Nat) := if u i then if u (i+1) then i+2 else i+1 else i

def tick (u : Bits) (m k i : Nat) := next u i * k / m

def choice (u : Bits) (m k i : Nat) : Kind :=
  if u i then .one else if tick u m k i < tick u m k (i+1) then .extra else .zero

def pos (q : Nat) (u : Bits) (m k i : Nat) := q*i + tick u m k i

structure Plan (q m k H : Nat) (u : Bits) where
  sym : Nat → Kind
  B : Nat → Nat
  start : B 0 = 0
  src : ∀ i, (sym i).bit = u i
  inc : ∀ i, B (i+1) = B i + (sym i).len q
  rep : ∀ i, B (i+m) = B i + (q*m+k)
  per : ∀ i, sym (i+m) = sym i
  sep : ∀ i j, i < j → j < i+H → sym i = .extra → sym j ≠ .extra
  low : ∀ i, B i*m ≤ (q*m+k)*i + 2*m
  high : ∀ i, (q*m+k)*i ≤ B i*m + m

private theorem bounds (u : Bits) (i : Nat) : i ≤ next u i ∧ next u i ≤ i+2 := by
  unfold next
  split <;> first | omega | split <;> omega

private theorem order (u : Bits) (hu : Law u) (i : Nat) :
    next u i ≤ next u (i+1) ∧ (u i = true → next u i = next u (i+1)) := by
  have e := (hu i).2
  unfold next
  cases hi : u i <;> cases hj : u (i+1) <;> cases hk : u (i+2) <;>
    simp [hi,hj,hk] at e ⊢ <;> omega

private theorem tick_mono (u : Bits) (hu : Law u) (m k : Nat) {i j : Nat} (h : i ≤ j) :
    tick u m k i ≤ tick u m k j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    exact Nat.le_trans ih (Nat.div_le_div_right (Nat.mul_le_mul_right _ (order u hu j).1))

private theorem sparse {m k H : Nat} (u : Bits) (hm : 0 < m)
    (s : (H+2)*k ≤ m) (i j : Nat) (h : j ≤ i+H) :
    tick u m k j ≤ tick u m k i + 1 := by
  have e : next u j ≤ next u i + (H+2) := by
    have := bounds u i
    have := bounds u j
    omega
  have h1 := Nat.mul_le_mul_right k e
  rw [Nat.add_mul] at h1
  have h2 := Nat.div_le_div_right (c := m)
    (show next u j*k ≤ next u i*k + m by omega)
  rwa [Nat.add_div_right _ hm] at h2

def plan {m k H q : Nat} {u : Bits} (hu : Law u) (per : ∀ i, u (i+m) = u i)
    (hm : 0 < m) (hH : 0 < H) (s : (H+2)*k ≤ m) : Plan q m k H u := by
  have three := Nat.le_trans (Nat.mul_le_mul_right k (show 3 ≤ H+2 by omega)) s
  have periodic (i : Nat) : tick u m k (i+m) = tick u m k i + k := by
    have hn : next u (i+m) = next u i + m := by
      unfold next
      rw [per,show i+m+1 = i+1+m by omega,per]
      split <;> first | omega | split <;> omega
    unfold tick
    rw [hn,Nat.add_mul,Nat.add_mul_div_left _ _ hm]
  refine ⟨choice u m k, pos q u m k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have f := Nat.mul_le_mul_right k (bounds u 0).2
    simp only [Nat.zero_add] at f
    simp [pos,tick,Nat.div_eq_of_lt (show next u 0 * k < m by omega)]
  · intro i
    unfold choice
    cases e : u i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> first | rfl | split <;> rfl
  · intro i
    have h := tick_mono u hu m k (show i ≤ i+1 by omega)
    have h' := sparse u hm s i (i+1) (by omega)
    unfold pos choice
    rw [Nat.mul_succ]
    split
    · rename_i hi
      have : tick u m k i = tick u m k (i+1) := by unfold tick; rw [(order u hu i).2 hi]
      simp only [Kind.len]; omega
    · split <;> simp only [Kind.len] <;> omega
  · intro i
    unfold pos
    rw [Nat.mul_add,periodic]
    omega
  · intro i
    unfold choice
    rw [per,show i+m+1 = i+1+m by omega,periodic,periodic]
    simp
  · intro i j lt near e f
    have h := tick_mono u hu m k (show i+1 ≤ j by omega)
    have h' := sparse u hm s i (j+1) (by omega)
    have rises (a : Nat) (ha : choice u m k a = Kind.extra) :
        tick u m k a < tick u m k (a+1) := by
      unfold choice at ha
      split at ha
      · contradiction
      split at ha <;> first | assumption | contradiction
    have := rises i e
    have := rises j f
    omega
  · intro i
    have e := Nat.div_mul_le_self (next u i*k) m
    have e' := Nat.mul_le_mul_right k (bounds u i).2
    rw [Nat.add_mul,Nat.mul_comm i] at e'
    unfold pos tick
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_right_comm q i m]
    omega
  · intro i
    have e := Nat.div_add_mod (next u i*k) m
    rw [Nat.mul_comm m] at e
    have e' := Nat.mul_le_mul_right k (bounds u i).1
    rw [Nat.mul_comm i] at e'
    have := Nat.mod_lt (next u i*k) hm
    unfold pos tick
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_right_comm q i m]
    omega

end Variable
