import Intermediate.IGridSchedulePackets
import Intermediate.IGridSchedulePulse

/-!
# Mask layout for 50 ≤ A < 240

Groups 1,2,3,4 are guards for levels 1,3,2,4. Group 5 handles the
highest level and the correction. From A = 62 on, group 7 occupies
the gap between level 4 and the highest level. Groups 6 and (for
A ≥ 64) 8 carry the token in low and high bytes. The remaining groups
advance on every transition.
-/
namespace IGrid.Slim

def radius (A : Nat) := if A < 62 then 1024 else 4096

variable {A m h : Nat}

def low (w : Nat → Fin (4*A+2)) := fun i => (w i).val
def high (w : Nat → Fin (4*A+2)) := fun i => (w i).val/256

def mask (ii : Nat → Bool) (w : Nat → Fin (4*A+2)) (k u : Nat) : Bool :=
  if u=1 then pulse 4 2 k
  else if u=2 then pulse 64 4 k
  else if u=3 then pulse 16 2 k
  else if u=4 then pulse 256 4 k
  else if u=5 then fused (radius A) ii k
  else if u=6 then Packets.signal (low w) k
  else if u=7 ∧ 62 ≤ A then pulse 1024 16 k
  else if u=8 ∧ 64 ≤ A then Packets.signal (high w) k
  else true

theorem rad (A : Nat) : radius A=1024 ∨ radius A=4096 := by unfold radius;split <;> omega

theorem div16 (A : Nat) : 16 ∣ 4*radius A := by
  rw [Nat.dvd_iff_mod_eq_zero]
  rcases rad A with h|h <;> rw [h] <;> decide

variable (ii : Nat → Bool) (w : Nat → Fin (4*A+2))

theorem outer (ha : 50 ≤ A) (sh : Grid.Shape m A h) (k u : Nat) (hu : m ≤ u+1) :
    mask ii w k u = true := by
  have := sh.high
  unfold mask
  repeat' first | rfl | omega | split

theorem neighbors (k u : Nat) :
    mask ii w k u = true ∨ mask ii w k (u+1) = true := by
  have p (v : Nat → Nat) (h : k%16=15) : Packets.signal v k = true :=
    Packets.last _ _ h
  have fused_on (h : k%16 ≠ 15) : fused (radius A) ii k = true := by
    simp [fused,pulse]
    rcases rad A with r|r <;> rw [r] <;> omega
  rcases (show u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ 8 ≤ u by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hu
  · exact .inl rfl
  · simp [mask,pulse];omega
  · simp [mask,pulse];omega
  · simp [mask,pulse];omega
  · by_cases e : k%16=15
    · left; change pulse 256 4 k = true; simp [pulse];omega
    exact .inr (fused_on e)
  · by_cases e : k%16=15
    · exact .inr (p _ e)
    exact .inl (fused_on e)
  · by_cases e : k%16=15
    · exact .inl (p _ e)
    right
    simp [mask,pulse]
    omega
  · by_cases e : k%16=15
    · right
      simp [mask,p (high w) e]
    left
    simp [mask,pulse]
    omega
  · right
    unfold mask
    repeat' first | rfl | omega | split

theorem four (k u : Nat) (hu : u=1 ∨ u=6) : weight (mask ii w) u k 4 %4 ≠ 0 := by
  rcases hu with rfl|rfl
  · exact pulse_miss (c:=2) (p:=4) (fun _ => rfl) (by decide) (by decide) (by decide)
      (by decide) k
  exact Packets.four (v:=low w) (fun _ => rfl) k

theorem guard (ha : 50 ≤ A) (hi : A < 240) (sh : Grid.Shape m A h)
    (d : Nat) (hd : 0<d) (sm : d<50*A) :
    ∃ u, u<m ∧ ∀ k, weight (mask ii w) u k d %4 ≠ 0 := by
  have width := sh.high
  by_cases e : d%4=0
  · by_cases g : d/4%4=0
    · by_cases gg : d/16%4=0
      · by_cases ggg : d/64%4=0
        · by_cases gggg : d/256%4=0
          · by_cases step : 62 ≤ A ∧ d/1024%4 ≠ 0
            · refine ⟨7,by omega,pulse_miss (c:=16) (p:=1024) ?_ (by decide)
                (by omega) e step.2⟩
              intro k
              simp [mask,step.1]
            have f : d=radius A ∨ d=2*radius A := by unfold radius;split <;> omega
            exact ⟨5,by omega,fused_miss (rad A) (ii:=ii) (fun _ => rfl) f⟩
          exact ⟨4,by omega,pulse_miss (c:=4) (p:=256) (fun _ => rfl) (by decide)
            (by omega) e gggg⟩
        exact ⟨2,by omega,pulse_miss (c:=4) (p:=64) (fun _ => rfl) (by decide)
          (by omega) e ggg⟩
      exact ⟨3,by omega,pulse_miss (c:=2) (p:=16) (fun _ => rfl) (by decide)
        (by omega) e gg⟩
    exact ⟨1,by omega,pulse_miss (c:=2) (p:=4) (fun _ => rfl) (by decide) e e g⟩
  refine ⟨0,by omega,?_⟩
  intro k
  rw [Scheduling.all_weight (mask:=mask ii w) (j:=0) (fun _ => rfl)]
  exact e

theorem guards (ha : 50 ≤ A) (hi : A < 240) (sh : Grid.Shape m A h) :
    MiniGuards m A (mask ii w) where
  first _ := rfl
  top k := outer ii w ha sh k _ (by omega)
  next k u _ := neighbors ii w k u
  four := four ii w
  guard := guard ii w ha hi sh

theorem recover (hi : A < 240) (a b : Nat) (eq : ∀ j, j<16 →
    mask ii w (16*a+j) = mask ii w (16*b+j)) : w a=w b := by
  have h₁ := (w a).isLt
  have h₂ := (w b).isLt
  have first : low w a%256 = low w b%256 :=
    Packets.recover (v:=low w) a b (fun j hj => congrFun (eq j hj) 6)
  unfold low at first
  apply Fin.ext
  by_cases small : A<64
  · omega
  have other : high w a%256 = high w b%256 := by
    apply Packets.recover
    intro j hj
    simpa [mask,Nat.le_of_not_lt small] using congrFun (eq j hj) 8
  unfold high at other
  omega

end IGrid.Slim
