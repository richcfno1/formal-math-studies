import Prices
/-! Forward construction. A profile decides where to spend available probability.
At zero-price ties there is a real choice of profile. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

def prior (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (x : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ i ∈ range h, entry b L r h i * x i

def free (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (x : ℕ → ℝ) (h : ℕ) : ℝ :=
  rhs r h - prior b L r x h

def spend (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (A : ℕ → ℝ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  min (1 - mass x i) (A i * free b L r x i / b)

def stages (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (A : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | n+1 => spend b L r A (stages b L r A n)

def fill (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (A : ℕ → ℝ) := stages b L r A (b+1)

structure Profile (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (A : ℕ → ℝ) : Prop where
  lo : ∀ i ≤ b, 0 ≤ A i
  hi : ∀ i ≤ b, A i ≤ 1
  active : ∀ i ≤ b, 0 < price b L r i → A i = 1
  tight : ∀ i ≤ b, 0 < A i → col b L r (price b L r) i = 1

variable {A : ℕ → ℝ}

theorem row_prefix (hh : h ≤ b) (x : ℕ → ℝ) (r : ℝ) :
    row b L r x h = ∑ i ∈ range (h+1), entry b L r h i * x i := by
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro i _ hi
  simp only [mem_range] at hi
  rw [entry, ite_eq_right (by omega), zero_mul]

theorem row_split (l : Law b L) (hh : h ≤ b) (x : ℕ → ℝ) (r : ℝ) :
    row b L r x h = prior b L r x h + b * x h := by
  rw [row_prefix hh, sum_range_succ, diag l hh]
  rfl

theorem free_step (l : Law b L) (hr : 1 ≤ r) (hh : h+1 ≤ b)
    (hn : ∀ i < h+1, 0 ≤ x i) (hf : row b L r x h ≤ rhs r h) :
    (r-1) * (1 - mass x (h+1)) ≤ free b L r x (h+1) := by
  have he : prior b L r x (h+1) - row b L r x h ≤ (r-1) * mass x (h+1) := by
    rw [prior, row_prefix (by omega : h ≤ b), ← sum_sub_distrib, mass, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hu := mem_days.mp hi
    rw [← sub_mul]
    apply mul_le_mul_of_nonneg_right _ (hn _ (mem_range.mp hi))
    have hv := entry_jump l (le_trans zero_le_one hr) hu (Nat.le_succ h) hh
    simpa using hv
  unfold free
  unfold rhs at *
  push_cast
  linarith

theorem spend_agree (h : ∀ k < i, x k = y k) :
    spend b L r A x i = spend b L r A y i := by
  have hm : mass x i = mass y i := sum_congr rfl fun k hk => h k (mem_range.mp hk)
  have hp : prior b L r x i = prior b L r y i :=
    sum_congr rfl fun k hk => by rw [h k (mem_range.mp hk)]
  rw [spend, spend, hm, free, free, hp]

theorem fill_fixed (hi : i ≤ b) : fill b L r A i = spend b L r A (fill b L r A) i := by
  suffices H : ∀ n k, k < n → stages b L r A n k = stages b L r A (n+1) k from
    H (b+1) i (by omega)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro k hk
    change spend b L r A (stages b L r A n) k =
      spend b L r A (stages b L r A (n+1)) k
    exact spend_agree fun j hj => ih j (by omega)

/-- Inductive state just before and just after an update. -/
theorem fill_inv (l : Law b L) (hb : 0 < b) (hr : 1 ≤ r) (ha : Profile b L r A)
    {i : ℕ} (hi : i ≤ b) :
    let p := fill b L r A
    (∀ j < i+1, 0 ≤ p j) ∧ mass p (i+1) ≤ 1 ∧ row b L r p i ≤ rhs r i ∧
    (r-1)*(1 - mass p i) ≤ free b L r p i := by
  let p := fill b L r A
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have before : (∀ j < i, 0 ≤ p j) ∧ mass p i ≤ 1 ∧
        (r-1)*(1 - mass p i) ≤ free b L r p i := by
      cases i with
      | zero => simp [mass, free, prior, rhs]
      | succ k =>
        obtain ⟨hn, hsum, hf, _⟩ := ih k (by omega) (by omega)
        exact ⟨hn, hsum, free_step l hr hi hn hf⟩
    obtain ⟨hn, hsum, hf⟩ := before
    have hfree := le_trans (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hsum)) hf
    have hu₀ := mul_nonneg (ha.lo i hi) hfree
    have hu₁ := mul_le_of_le_one_left hfree (ha.hi i hi)
    have step : 0 ≤ p i ∧ p i ≤ 1-mass p i ∧ p i ≤ free b L r p i / b := by
      have h₁ := sub_nonneg.mpr hsum
      have h₂ := div_nonneg hu₀ hp.le
      have he : p i = spend b L r A p i := fill_fixed hi
      rw [he, spend]
      exact ⟨le_min h₁ h₂, min_le_left _ _, (min_le_right _ _).trans
        (div_le_div_of_nonneg_right hu₁ hp.le)⟩
    refine ⟨?_, ?_, ?_, hf⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (mem_days.mp (mem_range.mpr hj)) with he | ht
      · subst j; exact step.1
      · exact hn j ht
    · change mass p (i+1) ≤ 1
      rw [mass_succ]
      linarith only [step.2.1]
    · change row b L r p i ≤ rhs r i
      rw [row_split l hi]
      have hv := (le_div_iff₀ hp).mp step.2.2
      unfold free at hv
      linarith only [hv]

theorem fill_pack (l : Law b L) (hb : 0 < b) (hr : 1 ≤ r) (ha : Profile b L r A) :
    Pack b L r (fill b L r A) :=
  ⟨fun i hi => (fill_inv l hb hr ha hi).1 i (by omega),
   fun _ hh => (fill_inv l hb hr ha hh).2.2.1⟩

theorem mass_mono (hx : Pack b L r x) {u v : ℕ} (hu : u ≤ v) (hv : v ≤ b+1) :
    mass x u ≤ mass x v :=
  sum_le_sum_of_subset_of_nonneg (range_mono hu) fun i hi _ =>
    hx.pos i (by have := mem_range.mp hi; omega)

theorem fill_inactive (l : Law b L) (hb : 0 < b) (hr : 1 ≤ r)
    (ha : Profile b L r A) (hi : i ≤ b) (h0 : A i = 0) : fill b L r A i = 0 := by
  have hx := fill_pack l hb hr ha
  have hm := (mass_mono hx (Nat.le_succ i) (Nat.succ_le_succ hi)).trans
    (fill_inv l hb hr ha hi).2.1
  rw [fill_fixed hi, spend, h0, zero_mul, zero_div, min_eq_right (sub_nonneg.mpr hm)]

theorem fill_raw (hi : i ≤ b) (hm : mass (fill b L r A) (i+1) < 1) :
    fill b L r A i = A i * free b L r (fill b L r A) i / b := by
  let p := fill b L r A
  have hv : p i < 1 - mass p i := by
    rw [mass_succ] at hm
    exact lt_sub_iff_add_lt.mpr (by rw [add_comm]; exact hm)
  have he : p i = spend b L r A p i := fill_fixed hi
  rw [spend] at he
  by_cases hl : 1 - mass p i ≤ A i * free b L r p i / b
  · rw [min_eq_left hl] at he
    exact (hv.ne he).elim
  · rwa [min_eq_right (le_of_not_ge hl)] at he

theorem fill_tight (l : Law b L) (hb : 0 < b) (hi : i ≤ b) (ha : A i = 1)
    (hm : mass (fill b L r A) (i+1) < 1) :
    row b L r (fill b L r A) i = rhs r i := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have ht := fill_raw hi hm
  rw [ha, one_mul, eq_div_iff hp.ne', free] at ht
  rw [row_split l hi]
  linarith only [ht]

theorem fill_mass (l : Law b L) (hb : 0 < b) (hr : 1 ≤ r) (hm : Profile b L r A) :
    mass (fill b L r A) (b+1) = min 1 (score b L r) := by
  let p := fill b L r A
  let y := price b L r
  have hx : Pack b L r p := fill_pack l hb hr hm
  have hy : Cover b L r y := price_cover l hb r
  have h₁ : mass p (b+1) ≤ 1 := (fill_inv l hb hr hm le_rfl).2.1
  have h₂ : mass p (b+1) ≤ score b L r := dual_bound hx hy
  refine le_antisymm (le_min h₁ h₂) ?_
  rcases h₁.eq_or_lt with he | hlt
  · exact (min_le_left _ _).trans he.ge
  apply (min_le_right _ _).trans
  change cost b r y ≤ mass p (b+1)
  calc
    _ = ∑ h ∈ range (b+1), row b L r p h * y h := by
      refine sum_congr rfl fun h hh => ?_
      have hd := mem_days.mp hh
      rcases (hy.pos h hd).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, mul_zero]
      · have hv := (mass_mono hx (Nat.succ_le_succ hd) le_rfl).trans_lt hlt
        rw [show row b L r p h = rhs r h from fill_tight l hb hd (hm.active h hd hpos) hv]
    _ = _ := transpose_sum
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      by_cases ha : 0 < A i
      · rw [show col b L r y i = 1 from hm.tight i (mem_days.mp hi) ha, one_mul]
      · rw [show p i = 0 from fill_inactive l hb hr hm (mem_days.mp hi)
          (le_antisymm (le_of_not_gt ha) (hm.lo _ (mem_days.mp hi))), mul_zero]

def active (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (i : ℕ) : ℝ :=
  if 0 < price b L r i then 1 else 0

theorem active_profile (l : Law b L) (hb : 0 < b) (r : ℝ) :
    Profile b L r (active b L r) := by
  refine ⟨fun i _ => ?_, fun i _ => ?_, fun i _ h => ?_, fun i hi h => ?_⟩
  · unfold active; split <;> simp
  · unfold active; split <;> simp
  · exact ite_eq_left h
  · apply price_tight l hb hi
    by_contra hn
    rw [active, ite_eq_right hn] at h
    exact lt_irrefl _ h

theorem wins_iff (l : Law b L) (hb : 0 < b) (hr : 1 ≤ r) :
    Wins b L r ↔ 1 ≤ score b L r := by
  constructor
  · rintro ⟨x, hx, he⟩
    exact he.ge.trans (dual_bound hx (price_cover l hb r))
  · intro h
    exact ⟨_, fill_pack l hb hr (active_profile l hb r), (fill_mass l hb hr (active_profile l hb r)).trans (min_eq_left h)⟩

end Ski
