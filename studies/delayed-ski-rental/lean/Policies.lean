import Rigidity
/-! A triangular parametrization of the entire set of optimal laws.
Equality of vectors is always restricted to the actual days. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

variable {A : ℕ → ℝ}

def encode (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  b * x i / free b L r x i

def Tie (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (i : ℕ) :=
  price b L r i = 0 ∧ col b L r (price b L r) i = 1

theorem spend_eq (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (hx : Pack b L r x) (hm : mass x (b+1) = 1) (hi : i ≤ b) :
    x i = spend b L r (encode b L r x) x i := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hl := mass_mono hx (Nat.succ_le_succ hi) le_rfl
  rw [hm, mass_succ] at hl
  rw [spend, encode, div_mul_cancel₀ _ (strict_free l hb hc hx hm hi).ne',
    mul_div_cancel_left₀ _ hp.ne', min_eq_right (by linarith only [hl])]

theorem encode_profile (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (hx : Pack b L r x) (hm : mass x (b+1) = 1) :
    Profile b L r (encode b L r x) := by
  have hy := complementary hx (price_cover l hb r) (hm.trans hc.2.symm)
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi hp => ?_, fun i hi hp => ?_⟩
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg b) (hx.pos i hi))
      (strict_free l hb hc hx hm hi).le
  · rw [encode, div_le_one (strict_free l hb hc hx hm hi), free, le_sub_iff_add_le',
      ← row_split l hi]
    exact hx.fits i hi
  · rw [encode, div_eq_iff (strict_free l hb hc hx hm hi).ne', one_mul,
      free, ← hy.2 i hi hp, row_split l hi, add_sub_cancel_left]
  · apply hy.1 i hi
    exact (hx.pos i hi).lt_of_ne fun he => by
      rw [encode, ← he, mul_zero, zero_div] at hp
      exact lt_irrefl _ hp

theorem fill_encode (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (hx : Pack b L r x) (hm : mass x (b+1) = 1) (hi : i ≤ b) :
    fill b L r (encode b L r x) i = x i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [fill_fixed hi]
    exact (spend_agree (fun j hj => ih j hj (by omega))).trans (spend_eq l hb hc hx hm hi).symm

theorem encode_fill (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (ha : Profile b L r A) (hi : i ≤ b) :
    encode b L r (fill b L r A) i = A i := by
  obtain ⟨hx,hm⟩ := critical_policy l hb hc ha
  rw [encode, div_eq_iff (strict_free l hb hc hx hm hi).ne']
  rcases hi.eq_or_lt with he | hlt
  · subst i
    have ht := complementary hx (price_cover l hb r) (hm.trans hc.2.symm)
    have hp := price_end_pos hb L r
    rw [ha.active _ le_rfl hp, one_mul, free, ← ht.2 _ le_rfl hp, row_split l le_rfl,
      add_sub_cancel_left]
  · rw [fill_raw hi (room l hb hc hx hm hlt), mul_div_cancel₀ _ (Nat.cast_pos.mpr hb).ne']

theorem encode_pos (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (hx : Pack b L r x) (hm : mass x (b+1) = 1) (hi : i ≤ b) :
    0 < encode b L r x i ↔ 0 < x i := by
  rw [encode, lt_div_iff₀ (strict_free l hb hc hx hm hi), zero_mul,
    mul_pos_iff_of_pos_left (Nat.cast_pos.mpr hb)]

theorem profile_support (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (ha : Profile b L r A) (hi : i ≤ b) :
    0 < fill b L r A i ↔ 0 < A i := by
  obtain ⟨hx,hm⟩ := critical_policy l hb hc ha
  exact (encode_pos l hb hc hx hm hi).symm.trans (by rw [encode_fill l hb hc ha hi])

theorem tie_realization (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (f : ℕ → ℝ) (hf : ∀ i ≤ b, Tie b L r i → 0 ≤ f i ∧ f i ≤ 1) :
    ∃ x, Pack b L r x ∧ mass x (b+1) = 1 ∧
      ∀ i ≤ b, Tie b L r i → encode b L r x i = f i := by
  classical
  let A := fun i => if Tie b L r i then f i else active b L r i
  have ha := active_profile l hb r
  have hp : Profile b L r A := by
    unfold A
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi h => ?_, fun i hi h => ?_⟩
    · split
      · exact (hf _ hi ‹_›).1
      · exact ha.lo i hi
    · split
      · exact (hf _ hi ‹_›).2
      · exact ha.hi i hi
    · rw [ite_eq_right (show ¬Tie b L r i from fun e => h.ne' e.1)]
      exact ha.active i hi h
    · split at h
      · exact (show Tie b L r i from ‹_›).2
      · exact ha.tight i hi h
  obtain ⟨hx,hm⟩ := critical_policy l hb hc hp
  exact ⟨_,hx,hm, fun i hi h => (encode_fill l hb hc hp hi).trans (ite_eq_left h)⟩

theorem uniqueness_iff (l : Law b L) (hb : 0 < b) (hc : Critical b L r) :
    (∀ x y, Pack b L r x → mass x (b+1) = 1 → Pack b L r y → mass y (b+1) = 1 →
      ∀ i ≤ b, x i = y i) ↔ ∀ i ≤ b, ¬Tie b L r i := by
  constructor
  · intro hu i hi ht
    obtain ⟨x,hx,hm,he⟩ := tie_realization l hb hc (fun _ => 1) (by simp)
    obtain ⟨y,hy,hn,hf⟩ := tie_realization l hb hc (fun _ => 0) (by simp)
    have hp := (encode_pos l hb hc hx hm hi).mp ((he i hi ht).symm ▸ zero_lt_one)
    rw [hu _ _ hx hm hy hn i hi] at hp
    exact ((encode_pos l hb hc hy hn hi).mpr hp).ne' (hf i hi ht)
  · intro hn x y hx hm hy hk i hi
    have h₁ := encode_profile l hb hc hx hm
    have h₂ := encode_profile l hb hc hy hk
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have he : encode b L r x i = encode b L r y i := by
        rcases ((price_cover l hb r).pos i hi).eq_or_lt with e | p
        · have hh := fun ht => hn i hi ⟨e.symm,ht⟩
          have ex := le_antisymm (not_lt.mp fun h => hh (h₁.tight i hi h)) (h₁.lo i hi)
          have ey := le_antisymm (not_lt.mp fun h => hh (h₂.tight i hi h)) (h₂.lo i hi)
          exact ex.trans ey.symm
        · rw [h₁.active i hi p, h₂.active i hi p]
      have hf : prior b L r x i = prior b L r y i := by
        refine sum_congr rfl fun j hj => ?_
        rw [ih j (mem_range.mp hj) ((mem_range.mp hj).le.trans hi)]
      have hp : (0:ℝ) < b := by exact_mod_cast hb
      unfold encode at he
      rw [show free b L r y i = free b L r x i by rw [free, free, hf]] at he
      exact mul_left_cancel₀ hp.ne' ((div_left_inj₀ (strict_free l hb hc hx hm hi).ne').mp he)

end Ski
