import Stationary

/-!
For fixed initial gaps, recover the complete family of speed masks giving a prescribed
terminal state. A contact value at a slow site has no dependence on the other slow sites.
-/

noncomputable section
namespace Traffic

variable {s v w : ℤ → ℝ} {c δ : ℝ} {n : ℕ}

theorem constant_floor (hn : 0 < n) (c : ℝ) : FloorSpeed (fun _ => c) c n :=
  ⟨fun _ => le_rfl, fun _ => ⟨0,hn,rfl⟩⟩

def base (s : ℤ → ℝ) (c : ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  contact s (fun _ => c) c n i

theorem base_le (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (i : ℤ) : base s c n i ≤ contact s v c n i := by
  obtain ⟨d,_,_,e⟩ := contact_hit s hv i
  rw [← e]
  exact contact_le hn hs hδ (constant_floor hn c) ⟨0,Nat.zero_le _,rfl⟩

theorem slow_contact (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) {i : ℤ} (a : v i = c) :
    contact s v c n i = base s c n i := by
  apply le_antisymm _ (base_le hn hs hδ hv i)
  obtain ⟨d,_,_,e⟩ := contact_hit s (constant_floor hn c) i
  rw [base, ← e]
  exact contact_le hn hs hδ hv ⟨0,Nat.zero_le _,by simpa using a⟩

theorem fast_terminal (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (hc : Cyclic v n) {i : ℤ} (a : v i ≠ c) :
    terminal s v c n i = c := by
  have e := terminal_flow hn hs hδ hv hc i
  rcases le_total (v i) (terminal s v c n i) with h|h
  · rw [min_eq_left h] at e
    contradiction
  · rwa [min_eq_right h] at e

theorem equal_offsets (h : terminal s v c n = terminal s w c n) (i : ℤ) (k : ℕ) :
    contact s v c n i - contact s w c n i =
      contact s v c n (i+k) - contact s w c n (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := congrFun h (i+k)
    unfold terminal at a
    rw [ih, Nat.cast_succ, ← add_assoc]
    linarith

theorem equal_le (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (hw : FloorSpeed w c n)
    (h : terminal s v c n = terminal s w c n) (i : ℤ) :
    contact s v c n i ≤ contact s w c n i := by
  obtain ⟨j,_,a⟩ := hv.2 i
  have b := equal_offsets h i j
  rw [slow_contact hn hs hδ hv a] at b
  linarith [base_le hn hs hδ hw (i+j)]

theorem terminal_identifies_contact (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (hw : FloorSpeed w c n) :
    terminal s v c n = terminal s w c n ↔ contact s v c n = contact s w c n := by
  constructor
  · intro h
    exact funext fun i => le_antisymm (equal_le hn hs hδ hv hw h i) (equal_le hn hs hδ hw hv h.symm i)
  · intro h
    funext i
    unfold terminal
    rw [h]

def MaskRules (s w : ℤ → ℝ) (c : ℝ) (n : ℕ) (p : ℤ → ℝ) : Prop :=
  ∀ i, (w i = c → p i = base s c n i) ∧
    (w i ≠ c → p i = s i - c + p (i+1))

theorem contact_rules (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (hc : Cyclic v n) :
    MaskRules s v c n (contact s v c n) := by
  intro i
  refine ⟨slow_contact hn hs hδ hv, fun a => ?_⟩
  have b := fast_terminal hn hs hδ hv hc a
  unfold terminal at b
  linarith

theorem rules_unique (hw : FloorSpeed w c n) {p q : ℤ → ℝ}
    (a : MaskRules s w c n p) (b : MaskRules s w c n q) : p = q := by
  funext i
  obtain ⟨j,_,e⟩ := hw.2 i
  induction j generalizing i with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at e
    exact ((a i).1 e).trans ((b i).1 e).symm
  | succ j ih =>
    by_cases h : w i = c
    · exact ((a i).1 h).trans ((b i).1 h).symm
    · rw [(a i).2 h, (b i).2 h, ih (i+1) (by omega) (by rwa [show i+1+j = i+((j+1 : ℕ) : ℤ) by omega])]

/-- A nonnegative number obtained from the terminal profile and its contact potential. -/
def charge (s v : ℤ → ℝ) (c : ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  s i - c + contact s v c n (i+1) - base s c n i

theorem charge_parts (s v : ℤ → ℝ) (c : ℝ) (n : ℕ) (i : ℤ) :
    charge s v c n i = (terminal s v c n i - c) + (contact s v c n i - base s c n i) := by
  unfold charge terminal
  ring

theorem charge_nonneg (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (hc : Cyclic v n) (i : ℤ) :
    0 ≤ charge s v c n i := by
  rw [charge_parts]
  have a := (terminal_flow hn hs hδ hv hc i).ge.trans (min_le_right _ _)
  exact add_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr (base_le hn hs hδ hv i))

theorem mask_iff (hn : 0 < n) (hs : Loop s c n δ) (hδ : 0 ≤ δ)
    (hv : FloorSpeed v c n) (hc : Cyclic v n) (hw : FloorSpeed w c n) (hd : Cyclic w n) :
    terminal s v c n = terminal s w c n ↔
    ∀ i, 0 < charge s v c n i → (v i = c ↔ w i = c) := by
  rw [terminal_identifies_contact hn hs hδ hv hw]
  have a := contact_rules hn hs hδ hv hc
  have b := contact_rules hn hs hδ hw hd
  constructor
  · intro h i e
    rw [← h] at b
    unfold charge at e
    constructor
    · intro u
      by_contra g
      linarith [(a i).1 u,(b i).2 g]
    · intro u
      by_contra g
      linarith [(b i).1 u,(a i).2 g]
  · intro h
    refine rules_unique hw ?_ b
    intro i
    rcases (charge_nonneg hn hs hδ hv hc i).eq_or_lt with u|u
    · unfold charge at u
      by_cases d : v i = c
      · exact ⟨fun _ => (a i).1 d, fun _ => by linarith [(a i).1 d]⟩
      · exact ⟨fun _ => by linarith [(a i).2 d], fun _ => (a i).2 d⟩
    · exact ⟨fun d => (a i).1 ((h i u).mpr d), fun d => (a i).2 (mt (h i u).mp d)⟩

end Traffic
