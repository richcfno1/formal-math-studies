import Intermediate.IGridScheduleMiniBase

namespace IGrid.Slim

variable {m A h : Nat} (ii : Nat → Bool) (w : Nat → Fin (4*A+2))

private theorem edge (k : Nat)
    (hk : k%(4*radius A)=0 ∨ (k+1)%(4*radius A)=0 ∨ (k+2)%(4*radius A)=0)
    (u : Nat) : mask ii w k u =
      if u=6 then Packets.signal (low w) k
      else if u=8 ∧ 64≤A then Packets.signal (high w) k else true := by
  have p4 : pulse 4 2 k = true := by
    simp [pulse]
    rcases rad A with r|r <;> rw [r] at hk <;> omega
  have p16 : pulse 16 2 k = true := by
    simp [pulse]
    rcases rad A with r|r <;> rw [r] at hk <;> omega
  have p64 : pulse 64 4 k = true := by
    simp [pulse]
    rcases rad A with r|r <;> rw [r] at hk <;> omega
  have p256 : pulse 256 4 k = true := by
    simp [pulse]
    rcases rad A with r|r <;> rw [r] at hk <;> omega
  have p1024 : pulse 1024 16 k = true := by
    simp [pulse]
    rcases rad A with r|r <;> rw [r] at hk <;> omega
  have f : fused (radius A) ii k = true := by
    simp [fused,pulse]
    rcases rad A with r|r <;> rw [r] at hk ⊢ <;> omega
  simp only [mask,p4,p16,p64,p256,p1024,f]
  repeat' first | rfl | omega | split

theorem last (k : Nat) (hk : (k+1)%(4*radius A)=0) (u : Nat) : mask ii w k u=true := by
  have step : k%16=15 := by
    have t := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (div16 A) (Nat.dvd_of_mod_eq_zero hk))
    omega
  rw [edge ii w k (.inr (.inl hk))]
  simp [Packets.last _ _ step]

theorem before (k : Nat) (pos : 0<k) (hk : (k+1)%(4*radius A)=0) (u : Nat) :
    mask ii w (k-1) u = decide (u ≠ 6 ∧ (u ≠ 8 ∨ A < 64)) := by
  have step : (k-1)%16=14 := by
    have t := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (div16 A) (Nat.dvd_of_mod_eq_zero hk))
    omega
  rw [edge ii w (k-1) (.inr (.inr (by rwa [show k-1+2=k+1 by omega])))]
  simp only [Packets.before _ _ step]
  split <;> simp_all
  by_cases h : 64 ≤ A
  · simp [h,Nat.not_lt_of_ge h]
  simp [h,Nat.lt_of_not_le h]

theorem after (k : Nat) (hk : (k+1)%(4*radius A)=0) (u : Nat) :
    mask ii w (k+1) u=true := by
  have step := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (div16 A) (Nat.dvd_of_mod_eq_zero hk))
  rw [edge ii w (k+1) (.inl hk)]
  simp [Packets.start _ _ step]

private theorem pulse_net {p c j : Nat} (e : ∀ k, mask ii w k j = pulse p c k) (i : Nat)
    (hp : 0<p) (div : (4*radius A)%p=0) (cnt : (4*radius A)/p%4=0) :
    weight (mask ii w) j (i*(4*radius A)) (4*radius A)%4=0 := by
  have h := pulse_full e (i*(4*radius A)) hp div
  omega

theorem net (i j : Nat) : weight (mask ii w) j (i*(4*radius A)) (4*radius A)%4 =
    if j=5 ∧ ii i=true then 3 else 0 := by
  by_cases e : j=5
  · subst j
    simp only [true_and]
    exact fused_net (rad A) (ii:=ii) (fun _ => rfl) _
  rw [ite_eq_right (by omega : ¬ (j=5 ∧ ii i=true))]
  rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=6 ∨ j=7 ∧ 62≤A ∨ j=8 ∧ 64≤A ∨
      (j≠1 ∧ j≠2 ∧ j≠3 ∧ j≠4 ∧ j≠6 ∧ ¬(j=7 ∧ 62≤A) ∧ ¬(j=8 ∧ 64≤A)) by omega)
    with rfl|rfl|rfl|rfl|rfl|⟨rfl,ha⟩|⟨rfl,ha⟩|h
  · apply pulse_net ii w (p:=4) (c:=2) (fun _ => rfl) _ (by decide)
    all_goals rcases rad A with h|h <;> rw [h] <;> decide
  · apply pulse_net ii w (p:=64) (c:=4) (fun _ => rfl) _ (by decide)
    all_goals rcases rad A with h|h <;> rw [h] <;> decide
  · apply pulse_net ii w (p:=16) (c:=2) (fun _ => rfl) _ (by decide)
    all_goals rcases rad A with h|h <;> rw [h] <;> decide
  · apply pulse_net ii w (p:=256) (c:=4) (fun _ => rfl) _ (by decide)
    all_goals rcases rad A with h|h <;> rw [h] <;> decide
  · exact Packets.net (mask:=mask ii w) (j:=6) (v:=low w) (fun _ => rfl) (div16 A) _
  · apply pulse_net ii w (p:=1024) (c:=16) (by intro k; simp [mask,ha]) _ (by decide)
    all_goals rcases rad A with h|h <;> rw [h] <;> decide
  · exact Packets.net (mask:=mask ii w) (j:=8) (v:=high w) (by intro k; simp [mask,ha]) (div16 A) _
  · have on (k : Nat) : mask ii w k j = true := by
      unfold mask
      repeat' first | rfl | omega | split
    rw [Scheduling.all_weight on]
    omega

theorem per (J T : Nat) (ht : J*(4*radius A)=16*T)
    (hp : ∀ i, ii (i+J)=ii i) (hw : ∀ i, w (i+T)=w i) (k : Nat) :
    mask ii w (k+J*(4*radius A)) = mask ii w k := by
  have dvd (p : Nat) (d : p ∣ 1024) : p ∣ 4*radius A := by
    apply Nat.dvd_trans d
    rcases rad A with h|h <;> rw [h] <;> decide
  have pkt (v : Nat → Nat) (h : ∀ i, v (i+T)=v i) :
      Packets.signal v (k+J*(4*radius A)) = Packets.signal v k := by
    rw [ht,Packets.per h]
  have rp : 0 < radius A := by rcases rad A with h|h <;> omega
  funext j
  rw [mask,mask,pulse_periodic (dvd 4 (by decide)),pulse_periodic (dvd 16 (by decide)),
    pulse_periodic (dvd 64 (by decide)),pulse_periodic (dvd 256 (by decide)),
    pulse_periodic (dvd 1024 (by decide)),fused_periodic rp hp,
    pkt (low w) (by intro i; rw [low,low,hw]),pkt (high w) (by intro i; rw [high,high,hw])]

theorem make (ha : 50 ≤ A) (hi : A < 240) (sh : Grid.Shape m A h) :
    MiniSchedule m A (4*radius A) ii w (mask ii w) where
  toMiniGuards := guards ii w ha hi sh
  outside k l j hj := by rw [outer ii w ha sh k j (by omega),outer ii w ha sh l j (by omega)]
  mark _ := rfl
  recover := recover ii w hi
  last := last ii w
  before k pos hk u _ := before ii w k pos hk u
  after k hk u _ := after ii w k hk u
  net := net ii w
  per := per ii w

end IGrid.Slim

namespace IGrid

theorem mini_schedule {m A h : Nat} (ha : 50 ≤ A) (hi : A < 240) (sh : Grid.Shape m A h) :
    ∃ Q : Nat, 64*A ≤ Q ∧ 32 ∣ Q ∧
      ∀ (specialII : Nat → Bool) (w : Nat → Fin (4*A+2)),
        ∃ mask : Nat → Nat → Bool, MiniSchedule m A Q specialII w mask := by
  refine ⟨4*Slim.radius A,?_,?_,fun ii w => ⟨_,Slim.make ii w ha hi sh⟩⟩
  · unfold Slim.radius;split <;> omega
  · rcases Slim.rad A with h|h <;> rw [h] <;> decide

end IGrid
