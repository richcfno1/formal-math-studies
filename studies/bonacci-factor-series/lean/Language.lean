import Tower

/-!
A finite recognizer and the exact denominator on arbitrary nonempty input words.
-/

namespace Bonacci

def floorLetter (b : Word) : Nat := b.min?.getD 0

def ceilingLetter (b : Word) : Nat := b.max?.getD 0

theorem floor_spec {b : Word} (hb : b ≠ []) :
    floorLetter b ∈ b ∧ ∀ x ∈ b, floorLetter b ≤ x := by
  unfold floorLetter
  cases he : b.min? with
  | none => exact False.elim (hb (List.min?_eq_none_iff.mp he))
  | some x => exact List.min?_eq_some_iff.mp he

theorem ceiling_spec {b : Word} (hb : b ≠ []) :
    ceilingLetter b ∈ b ∧ ∀ x ∈ b, x ≤ ceilingLetter b := by
  unfold ceilingLetter
  cases he : b.max? with
  | none => exact False.elim (hb (List.max?_eq_none_iff.mp he))
  | some x => exact List.max?_eq_some_iff.mp he

def height (k : Nat) (b : Word) : Nat := floorLetter b / k

def base (k : Nat) (b : Word) : Word := b.map fun x => x - height k b * k

theorem normal_form {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ []) :
    Low k (base k b) ∧ raised k (base k b) (height k b) = b ∧
    ∀ x ∈ base k b, x ≤ ceilingLetter b - height k b * k := by
  have he : floorLetter b % k + height k b * k = floorLetter b := by
    rw [height, Nat.mul_comm, Nat.mod_add_div]
  obtain ⟨hl, hm⟩ := floor_spec hb
  refine ⟨⟨floorLetter b - height k b * k, List.mem_map.mpr ⟨_, hl, rfl⟩, ?_⟩, ?_, ?_⟩
  · have := Nat.mod_lt (floorLetter b) (show 0 < k by omega)
    omega
  · unfold raised lift base
    rw [List.map_map]
    apply Eq.trans _ (List.map_id b)
    apply List.map_congr_left
    intro x hx
    have := hm x hx
    simp only [Function.comp_apply, id_eq]
    omega
  · intro x hx
    obtain ⟨a, ha, ha'⟩ := List.mem_map.mp hx
    have ht : a - height k b * k = x := ha'
    have := (ceiling_spec hb).2 a ha
    omega

theorem tower_window {k M : Nat} (hk : 2 ≤ k) {b : Word} (hl : Low k b)
    (hm : ∀ x ∈ b, x ≤ M) (j : Nat) (hz : ∀ n, n < M+j*k+k → tower k b j n = 0) :
    ∀ n, tower k b j n = 0 := by
  induction j with
  | zero =>
    obtain ⟨x, hx, ht⟩ := hl
    rw [tower_zero] at hz ⊢
    apply D_clear hk
    intro n
    by_cases hn : n < M+k
    · exact D_initial hk hz n (by omega)
    rw [count_low hx ht]
    exact defect_bound hk hm n (by omega)
  | succ j ih =>
    rw [Nat.succ_mul] at hz
    have he : ∀ n, n < M+j*k+k+k → counts k (lift k (raised k b j)) n = 0 := by
      rw [tower, raised_succ, show M+(j*k+k)+k=M+j*k+k+k by omega] at hz
      exact hz
    have ht := ih (zero_down hk he)
    unfold tower at ht hz ⊢
    rw [raised_succ] at hz ⊢
    apply D_clear hk
    intro n
    by_cases hn : n < M+(j*k+k)+k
    · exact D_initial hk hz n hn
    have hg : ∀ x ∈ lift k (raised k b j), x ≤ M+j*k+k := by
      intro x hx
      obtain ⟨a, ha, he'⟩ := lift_mem.mp hx
      obtain ⟨c, hc, hc'⟩ := lift_mem.mp ha
      have := hm c hc
      omega
    rw [count_lift, plus, defect_bound hk hg n (by omega)]
    simp [delay, ht]

theorem first_window {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ []) :
    Appears k b ↔ b <:+: word k (ceilingLetter b + k - 1) := by
  refine ⟨fun ha => ?_, fun ha => ⟨_, ha⟩⟩
  obtain ⟨hl, he, hm⟩ := normal_form hk hb
  have hle : height k b * k ≤ ceilingLetter b := by
    have h := Nat.mod_add_div (floorLetter b) k
    rw [height, Nat.mul_comm]
    have := (ceiling_spec hb).2 _ (floor_spec hb).1
    omega
  apply (occ_pos hb).mp
  apply Classical.byContradiction
  intro hn
  have hz : ∀ n, n < ceilingLetter b - height k b * k + height k b * k + k →
      tower k (base k b) (height k b) n = 0 := by
    intro n h
    rw [tower, he]
    have ht := counts_mono hk b (show n ≤ ceilingLetter b+k-1 by omega)
    have hp := occ_nonneg b (word k n)
    unfold counts at *
    omega
  obtain ⟨n, h⟩ := (occurs_iff hb).mp ha
  have hw := tower_window hk hl hm _ hz n
  rw [tower, he] at hw
  exact h hw

def test (k : Nat) (b : Word) : Bool :=
  decide (0 < counts k b (ceilingLetter b + k - 1))

theorem test_correct {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ []) :
    test k b = true ↔ Appears k b := by
  simp only [test, counts, decide_eq_true_eq, occ_pos hb, first_window hk hb]

def exponent (k : Nat) (b : Word) : Nat :=
  height k b + (if test k (base k b) then 1 else 0)

theorem classification {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ [])
    (ha : Appears k b) : 0 < exponent k b ∧ Top k (counts k b) (exponent k b) := by
  obtain ⟨hl, he, _⟩ := normal_form hk hb
  have hn := low_ne hl
  unfold exponent
  by_cases h : test k (base k b) = true
  · rw [ite_eq_left h]
    have ht := tower_full hk hl ((test_correct hk hn).mp h) (height k b)
    rw [tower, he] at ht
    exact ⟨by omega, ht⟩
  rw [ite_eq_right h, Nat.add_zero]
  have hmiss : ¬ Appears k (base k b) := fun hx => h ((test_correct hk hn).mpr hx)
  cases hj : height k b with
  | zero =>
    rw [hj, raised_zero] at he
    exact False.elim (hmiss (he.symm ▸ ha))
  | succ j =>
    rw [hj] at he
    have ha' : Appears k (raised k (base k b) (j+1)) := by rw [he]; exact ha
    have ht := tower_reduced hk hn hmiss ((appears_level hk hn j).mp ha') j
    rw [tower, he] at ht
    exact ⟨by omega, ht⟩

theorem exceptional {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ [])
    (ha : Appears k b) (he : exponent k b = height k b) : floorLetter b % k = 0 := by
  obtain ⟨hl, hf, _⟩ := normal_form hk hb
  have hn := low_ne hl
  have hm : ¬ Appears k (base k b) := by
    intro h
    unfold exponent at he
    rw [ite_eq_left ((test_correct hk hn).mpr h)] at he
    omega
  apply Classical.byContradiction
  intro h
  have hz : ∀ i, counts k (base k b) i = 0 := by
    intro i
    apply Classical.byContradiction
    exact fun he' => hm ((occurs_iff hn).mpr ⟨i, he'⟩)
  have hpos : ∀ x ∈ base k b, 0 < x := by
    intro x hx
    obtain ⟨a, ha', hd⟩ := List.mem_map.mp hx
    have ht : a-height k b*k = x := hd
    have := (floor_spec hb).2 a ha'
    have hl' := Nat.mod_add_div (floorLetter b) k
    rw [height, Nat.mul_comm] at ht
    omega
  have hgt := (classification hk hb ha).1
  cases hj : height k b with
  | zero => omega
  | succ j =>
    rw [hj] at hf
    have hw : Appears k (raised k (base k b) (j+1)) := by rw [hf]; exact ha
    obtain ⟨n, hh⟩ := (occurs_iff (lift_ne k hn)).mp ((appears_level hk hn j).mp hw)
    apply hh
    apply D_clear hk _ n
    rw [count_lift_high hk hn hpos]
    intro i
    simp [delay, hz]

end Bonacci
