import URT.Signal

namespace URT

def wideM (n : Nat) : Nat := 2*(n/4)+2

theorem widePower (k : Nat) :
    12*(4*(k+3)+3) ≤ 2^(2*(k+3)+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1+3)+2 = 2*(k+3)+2+2 by omega, Nat.pow_add]
    omega

theorem wideSize {n : Nat} (hn : 13 ≤ n) : 12*n ≤ 2^wideM n := by
  have h := widePower (n/4-3)
  rw [show n/4-3+3 = n/4 by omega] at h
  unfold wideM
  omega

/-- A nonmultiple has a lowest changed binary digit. -/
theorem wideFactor {m r : Nat} (h : ¬2^m ∣ r) :
    ∃ a k, a < m ∧ r = 2^a*(2*k+1) := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    by_cases hh : 2^m ∣ r
    · obtain ⟨s,he⟩ := hh
      have ho : s%2 ≠ 0 := by
        intro h0
        apply h
        rw [he,Nat.pow_succ]
        exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h0)
      exact ⟨m,s/2,by omega,he.trans (congrArg (2^m * ·) (by omega))⟩
    · obtain ⟨a,k,ha,hk⟩ := ih hh
      exact ⟨a,k,by omega,hk⟩

def wideDigit (a x : Nat) : Bool := decide ((x/2^a)%2 = 1)

theorem wideFlip (a k x : Nat) :
    wideDigit a x ≠ wideDigit a (x + 2^a*(2*k+1)) := by
  unfold wideDigit
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
  by_cases h : x/2^a%2 = 1
  · simp [h,show ¬(x/2^a+(2*k+1))%2 = 1 by omega]
  · simp [h,show (x/2^a+(2*k+1))%2 = 1 by omega]

def wideIndex (v : Nat) : Nat :=
  if v%4 = 1 then 0
  else if v%4 = 2 then 1
  else if v%4 = 3 then 2+2*(v/4)
  else 1+2*(v/4)

theorem wideHigh {n a : Nat} (ha : 2 ≤ a) (hb : a < wideM n) :
    ∃ v, 0 < v ∧ v ≤ n ∧ wideIndex v = a := by
  unfold wideM at hb
  rcases show a%2 = 0 ∨ a%2 = 1 by omega with h|h
  · refine ⟨2*a-1,by omega,by omega,?_⟩
    simp [wideIndex,show (2*a-1)%4 = 3 by omega]
    omega
  · refine ⟨2*a-2,by omega,by omega,?_⟩
    simp [wideIndex,show (2*a-2)%4 = 0 by omega]
    omega

theorem wideWithin {n s v t : Nat} (hs : s = t%(n+1)) (hv : v ≤ n) (h : s ≤ v) :
    (t+(v-s))%(n+1) = v := by
  rw [← Nat.mod_add_mod,← hs,Nat.add_sub_of_le h,Nat.mod_eq_of_lt (by omega)]

theorem wideWrap {n s v t : Nat} (hs : s = t%(n+1)) (hv : v ≤ n) :
    (t+(n+1+v-s))%(n+1) = v := by
  have h : s < n+1 := hs.symm ▸ Nat.mod_lt t (Nat.succ_pos n)
  rw [← Nat.mod_add_mod,← hs,Nat.add_sub_of_le (by omega),Nat.add_comm (n+1),
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

/-- First nonnegative slot congruent to d modulo four from a start
position s, with a reset to d across the end of the row. -/
theorem wideLow {n d : Nat} (hn : 13 ≤ n) (hd : d = 1 ∨ d = 2) (t : Nat) :
    ∃ j, j < ((n+1)*d+3)/4 ∧ (t+j)%(n+1) ≠ 0 ∧
      wideIndex ((t+j)%(n+1)) = d-1 := by
  let s := t%(n+1)
  have hs : s < n+1 := Nat.mod_lt t (Nat.succ_pos n)
  let v := 4*((s+3-d)/4)+d
  have he : v = 4*((s+3-d)/4)+d := rfl
  have hi : s ≤ v ∧ v < s+4 ∧ 0 < v ∧ v%4 = d := by omega
  by_cases h : v ≤ n
  · refine ⟨v-s,?_,?_⟩
    · rcases hd with rfl|rfl <;> omega
    rw [wideWithin (s:=s) rfl h hi.1]
    rw [wideIndex,hi.2.2.2]
    rcases hd with rfl|rfl <;> simp <;> omega
  · refine ⟨n+1+d-s,?_,?_⟩
    · rcases hd with rfl|rfl <;> omega
    rw [wideWrap (s:=s) rfl (show d ≤ n by omega)]
    rcases hd with rfl|rfl <;> decide

theorem wideRow {n v : Nat} (hv : v ≤ n) (t : Nat) :
    ∃ j, j < n+1 ∧ (t+j)%(n+1) = v := by
  let s := t%(n+1)
  have hs : s < n+1 := Nat.mod_lt t (Nat.succ_pos n)
  by_cases h : s ≤ v
  · exact ⟨v-s,by omega,wideWithin rfl hv h⟩
  · exact ⟨n+1+v-s,by omega,wideWrap (s:=s) rfl hv⟩

theorem wideSpan {n a r : Nat} (ha : a ≤ r) :
    ((n+1)*a+3)/4 ≤ span n r := by
  have h : (n+1)*a ≤ (n+1)*r := Nat.mul_le_mul_left _ ha
  unfold span
  omega

theorem wideSlot {n a r : Nat} (hn : 13 ≤ n) (ha : a < wideM n)
    (hr : 2^a ≤ r) (t : Nat) :
    ∃ j, j < span n r ∧ (t+j)%(n+1) ≠ 0 ∧
      wideIndex ((t+j)%(n+1)) = a := by
  by_cases h : a < 2
  · have hd : a+1 = 1 ∨ a+1 = 2 := by omega
    obtain ⟨j,hj,hv,hi⟩ := wideLow hn hd t
    have hpow : a+1 ≤ r := by
      rcases show a = 0 ∨ a = 1 by omega with rfl|rfl <;> omega
    exact ⟨j,Nat.lt_of_lt_of_le hj (wideSpan hpow),hv,by omega⟩
  · have h4 : 4 ≤ r := Nat.le_trans (Nat.pow_le_pow_right (n:=2) (i:=2)
      (by decide) (show 2 ≤ a by omega)) hr
    obtain ⟨v,hv,hv',hi⟩ := wideHigh (by omega) ha
    obtain ⟨j,hj,he⟩ := wideRow hv' t
    refine ⟨j,Nat.lt_of_lt_of_le hj (Nat.le_trans ?_ (wideSpan h4)),?_⟩
    · omega
    rw [he]
    exact ⟨by omega,hi⟩

def wideBit (n t : Nat) : Bool :=
  wideDigit (wideIndex (t%(n+1))) (phase n t)

def wideBase (n : Nat) (hn : 13 ≤ n) : Base n (2^wideM n) where
  bit := wideBit n
  step t ht := by
    rw [wideBit,wideBit,Nat.add_mod_right,signalStep ht]
  avoid t r _ hr := by
    obtain ⟨a,k,ha,hk⟩ := wideFactor hr
    have hp : 2^a ≤ r := by
      rw [hk]
      simpa using Nat.mul_le_mul_left (2^a) (show 1 ≤ 2*k+1 by omega)
    obtain ⟨j,hj,hv,he⟩ := wideSlot hn ha hp t
    refine ⟨j,hj,hv,?_⟩
    unfold wideBit
    rw [signalResidue,he,signalCycle (show 0 < n by omega),hk]
    exact wideFlip _ _ _

theorem wide (n : Nat) (hn : 13 ≤ n) : Nonempty (Clock n) :=
  upgrade (by omega) (Or.inr (wideSize hn)) (wideBase n hn)

end URT
