import Words
namespace Minimum
open List
/-- Counts of adjacent strips indexed from a+1 through a+m. -/
def band (a m x : ℕ) := if a<x ∧ x≤a+m then 1 else 0

def strips : ℕ → ℕ → ℕ → Word
  | 0,_,_ => []
  | m+1,d,a => replicate d (a+1) ++ strips m d (a+1)

def ramp : ℕ → ℕ → ℕ → Word
  | 0,_,_ => []
  | m+1,d,a => replicate d (a+1) ++ [a] ++ ramp m d (a+1)

theorem split_band (a m x : ℕ) : band a (m+1) x = tick (a+1) x + band (a+1) m x := by
  unfold band tick
  split <;> split <;> split <;> omega

theorem strips_count (m d a x : ℕ) : (strips m d a).count x=d*band a m x := by
  induction m generalizing a with
  | zero => simp [strips,band]
  | succ m ih =>
    rw [strips,count_append,ih,split_band,Nat.mul_add]
    simp only [count_replicate,beq_iff_eq,tick]
    split <;> simp

theorem strips_length (m d a : ℕ) : (strips m d a).length=m*d := by
  induction m generalizing a with
  | zero => simp [strips]
  | succ m ih =>
    rw [strips,length_append,length_replicate,ih,Nat.succ_mul,Nat.add_comm]

theorem ramp_count (m d a x : ℕ) :
    (ramp m d a).count x + tick (a+m) x = tick a x + (d+1)*band a m x := by
  induction m generalizing a with
  | zero => simp [ramp,band]
  | succ m ih =>
    rw [ramp,count_append,count_append,split_band,Nat.mul_add (d+1),
      show a+(m+1)=a+1+m by omega]
    have rep : (replicate d (a+1)).count x=d*tick (a+1) x := by
      simp only [count_replicate,beq_iff_eq,tick]
      split <;> simp
    have one : [a].count x=tick a x := by simp [tick,count_cons]
    rw [rep,one]
    linarith only [ih (a+1)]

theorem ramp_length (m d a : ℕ) : (ramp m d a).length=m*(d+1) := by
  induction m generalizing a with
  | zero => simp [ramp]
  | succ m ih =>
    rw [ramp,length_append,length_append,length_replicate,ih,Nat.succ_mul]
    simp [Nat.add_comm]

theorem ramp_prefix {u m : ℕ} (h : u≤m) (d a : ℕ) : ramp u d a <+: ramp m d a := by
  induction u generalizing m a with
  | zero => simp [ramp]
  | succ u ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨v,e⟩ := ih (m:=m) (by omega) (a+1)
      exact ⟨v,by rw [ramp,ramp,List.append_assoc,e]⟩

/-- b=k-1, m=n-3. d is the number of already completed layers. -/
def fill (b m d : ℕ) : Word :=
  replicate b 1 ++ strips m (b-d) 2 ++ replicate (b-d-tick d 0) (m+3)

def stack (b m : ℕ) : ℕ → Word
  | 0 => []
  | d+1 => stack b m d ++ fill b m d ++ ramp (m+1) d 2

def front (b m d : ℕ) := stack b m d ++ fill b m d
def stopAt (b m d u : ℕ) := front b m d ++ ramp u d 2
def before (b m d : ℕ) := fill b m d ++ replicate d 3

theorem split (b m d : ℕ) :
    stack b m (d+1)=stack b m d ++ before b m d ++ [2] ++ ramp m d 3 := by
  rw [stack,ramp]
  simp [before,List.append_assoc]

theorem nested {s t : ℕ} (h : s≤t) (b m : ℕ) : stack b m s <+: stack b m t := by
  induction t with
  | zero => simp [show s=0 by omega]
  | succ t ih =>
    by_cases e : s=t+1
    · simp [e]
    rw [stack]
    exact (ih (by omega)).trans ((prefix_append _ _).trans (prefix_append _ _))

theorem reached {u m d b : ℕ} (hu : u≤m+1) (hd : d≤b) :
    stopAt b m d u <+: stack b m (b+1) := by
  obtain ⟨v,e⟩ := ramp_prefix hu d 2
  refine IsPrefix.trans (l₂:=stack b m (d+1)) ?_ (nested (by omega) _ _)
  exact ⟨v,by rw [stopAt,front,List.append_assoc,stack,e]⟩
end Minimum
