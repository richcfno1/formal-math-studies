import Ramp
namespace Minimum
open List
def base (b m x : ℕ) :=
  b*tick 1 x + b*band 2 m x + (b-1)*tick (m+3) x + tick 2 x

def stepWidth (b m u : ℕ) := b*(m+2)+u

theorem band_last (m x : ℕ) : band 2 (m+1) x = band 2 m x + tick (m+3) x := by
  unfold band tick
  split <;> split <;> split <;> omega

theorem rep_count (d a x : ℕ) : (replicate d a).count x=d*tick a x := by
  simp only [count_replicate,beq_iff_eq,tick]
  split <;> simp

theorem fill_count (b m d x : ℕ) :
    (fill b m d).count x =
      b*tick 1 x+(b-d)*band 2 m x+(b-d-tick d 0)*tick (m+3) x := by
  rw [fill,count_append,count_append,rep_count,strips_count,rep_count]

theorem first_front {b : ℕ} (m x : ℕ) :
    (front b m 0).count x + tick 2 x=base b m x := by
  simp [front,stack,fill_count,tick,base]

theorem next_fill {d b : ℕ} (hd : d+1≤b) (m x : ℕ) :
    (fill b m (d+1)).count x + (d+1)*band 2 (m+1) x + tick 2 x =
      base b m x + tick (m+3) x := by
  rw [fill_count,band_last,base,show tick (d+1) 0=0 by simp [tick],Nat.sub_zero]
  have a := congrArg (· * band 2 m x) (show b-(d+1)+(d+1)=b by omega)
  have e := congrArg (· * tick (m+3) x) (show b-(d+1)+(d+1)=b-1+1 by omega)
  linarith

theorem front_count {d b : ℕ} (hd : d≤b) (m x : ℕ) :
    (front b m d).count x + tick 2 x=(d+1)*base b m x := by
  induction d with
  | zero => rw [first_front,Nat.one_mul]
  | succ d ih =>
    have g := ramp_count (m+1) d 2 x
    rw [show 2+(m+1)=m+3 by omega] at g
    change (stack b m (d+1) ++ _).count x + _ = _
    rw [stack,count_append,count_append]
    have prev := ih (by omega)
    unfold front at prev
    linarith only [g,prev,next_fill hd m x]

theorem stop_count {d b : ℕ} (hd : d≤b) (m u x : ℕ) :
    (stopAt b m d u).count x+tick (2+u) x=(d+1)*(base b m x+band 2 u x) := by
  rw [stopAt,count_append]
  linarith only [front_count hd m x,ramp_count u d 2 x]

theorem fill_length (b m d : ℕ) :
    (fill b m d).length=b+m*(b-d)+(b-d-tick d 0) := by
  rw [fill,length_append,length_append,length_replicate,strips_length,length_replicate]

theorem front_length {d b : ℕ} (hb : 3≤b) (hd : d≤b) (m : ℕ) :
    (front b m d).length+1=(d+1)*(b*(m+2)) := by
  induction d with
  | zero =>
    simp [front,stack,fill_length,tick]
    have e : b-1+1=b := by omega
    linarith
  | succ d ih =>
    have prev := ih (by omega)
    unfold front at *
    rw [stack,length_append,length_append,ramp_length,fill_length,
      show tick (d+1) 0=0 by simp [tick],Nat.sub_zero]
    have e : b-(d+1)+(d+1)=b := by omega
    have g := congrArg (m * ·) e
    linarith

theorem stop_length {d b : ℕ} (hb : 3≤b) (hd : d≤b) (m u : ℕ) :
    (stopAt b m d u).length+1=(d+1)*stepWidth b m u := by
  rw [stopAt,length_append,ramp_length,stepWidth]
  linarith only [front_length hb hd m]

theorem complete (b m : ℕ) : stack b m (b+1) = stopAt b m b (m+1) := by
  rw [stack,stopAt,front]

theorem total_count (b m x : ℕ) :
    (stack b m (b+1)).count x + tick (m+3) x =
      (b+1)*(base b m x+band 2 (m+1) x) := by
  rw [complete]
  have f := stop_count (b:=b) le_rfl m (m+1) x
  rwa [show 2+(m+1)=m+3 by omega] at f

theorem total_length {b : ℕ} (hb : 3≤b) (m : ℕ) :
    (stack b m (b+1)).length = Target (b+1) (m+3) := by
  rw [complete,Target]
  have h := stop_length hb le_rfl m (m+1)
  unfold stepWidth at h
  rw [show m+3-1=m+2 by omega]
  have g : (b+1)*(b+1)*(m+2)=(stopAt b m b (m+1)).length+1+(b+1) := by linarith
  omega
end Minimum
