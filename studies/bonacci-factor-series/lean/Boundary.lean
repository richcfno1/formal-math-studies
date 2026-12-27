import Occurrences
import Denominator

/-!
The defect at each level counts contributions missed by whole-block counts.
Its support is controlled by both letters at each join.
-/

namespace Bonacci

def counts (k : Nat) (b : Word) : Series := fun n => occ b (word k n)

def Appears (k : Nat) (b : Word) : Prop := ∃ n, b <:+: word k n

theorem occurs_iff {k : Nat} {b : Word} (hb : b ≠ []) :
    Appears k b ↔ ∃ n, counts k b n ≠ 0 := by
  unfold Appears counts
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, Int.ne_of_gt ((occ_pos hb).mpr hn)⟩
  · rintro ⟨n, hn⟩
    have hp := occ_nonneg b (word k n)
    exact ⟨n, (occ_pos hb).mp (by omega)⟩

theorem counts_mono {k : Nat} (hk : 2 ≤ k) (b : Word) {m n : Nat} (h : m ≤ n) :
    counts k b m ≤ counts k b n := by
  induction h with
  | refl => exact Int.le_refl _
  | @step n _ ih =>
    have hh := occ_append b (word k n) (row k n 1)
    have ht := occ_nonneg b (row k n 1)
    unfold counts at *
    rw [word_step hk]
    omega

def ending (k : Nat) (b : Word) : Series :=
  fun a => if a < k then 0 else occ b (lift k (word k (a-k)))

def defect (k : Nat) (b : Word) : Series :=
  fun n => (D k ⊛ counts k b) n - ending k b n

def gap (k : Nat) (b : Word) (i n : Nat) : Int :=
  occ b (row k n i) - counts k b n + (D (k-i) ⊛ counts k b) n - ending k b (i+n)

theorem gap_root (k : Nat) (b : Word) (n : Nat) : gap k b 0 n = defect k b n := by
  simp [gap, counts, word, defect]

theorem gap_start {k i : Nat} (hi : i < k) (b : Word) : gap k b i 0 = occ b [i] := by
  simp [gap, ending, hi, conv_zero, D_zero, row, expand]

theorem gap_last {k i : Nat} (he : i+1 = k) (b : Word) (n : Nat) :
    gap k b i (n+1) = 0 := by
  unfold gap
  rw [show k-i=1 by omega, D_one, conv_unit, row_final he,
    show i+(n+1)=n+k by omega]
  simp [ending, show ¬ n+k < k by omega]

theorem gap_step {k i : Nat} (hi : i+1 < k) (b : Word) (n : Nat) :
    gap k b i (n+1) = gap k b (i+1) n + occ b (word k n ++ row k n (i+1))
      - occ b (word k n) - occ b (row k n (i+1)) := by
  unfold gap
  rw [show k-i=k-(i+1)+1 by omega, D_step (by omega), row_step hi,
    show i+(n+1)=i+1+n by omega]
  unfold counts
  omega

theorem gap_nonneg {k i : Nat} (hi : i < k) (b : Word) (n : Nat) : 0 ≤ gap k b i n := by
  induction n generalizing i with
  | zero => rw [gap_start hi]; exact occ_nonneg _ _
  | succ n ih =>
    by_cases he : i+1=k
    · rw [gap_last he]; exact Int.le_refl _
    have ht : i+1 < k := by omega
    rw [gap_step ht]
    have := ih ht
    have := occ_append b (word k n) (row k n (i+1))
    omega

theorem defect_nonneg {k : Nat} (hk : 2 ≤ k) (b : Word) (n : Nat) :
    0 ≤ defect k b n := by rw [← gap_root]; exact gap_nonneg (by omega) _ _

/-- A sufficient condition on letters for level a to contribute no new occurrence. -/
def Separated (k : Nat) (b : Word) (a : Nat) : Prop :=
  (a < k → occ b [a] = 0) ∧
  ∀ j m y, 1 ≤ j → j < k → j+m = a → y ≤ k → (y = k → j+1 = k) →
    (m = 0 → y = j) → m ∉ b ∨ y ∉ b

theorem gap_zero {k i : Nat} {b : Word} (hk : 2 ≤ k) (hi : i < k)
    (n : Nat) (h : Separated k b (i+n)) : gap k b i n = 0 := by
  induction n generalizing i with
  | zero => rw [gap_start hi]; exact h.1 hi
  | succ n ih =>
    by_cases he : i+1=k
    · exact gap_last he _ _
    have ht : i+1 < k := by omega
    have ea : i+(n+1)=i+1+n := by omega
    obtain ⟨v, hv⟩ := word_last k n
    obtain ⟨y, u, hu, hy, he', _, hh⟩ := row_head hk ht n
    have sep := h.2 (i+1) n y (by omega) ht ea.symm hy he' hh
    rw [gap_step ht, ih ht (ea ▸ h), hv, hu, occ_blocked v u sep]
    omega

theorem defect_zero {k n : Nat} {b : Word} (hk : 2 ≤ k)
    (h : Separated k b n) : defect k b n = 0 := by
  rw [← gap_root]
  apply gap_zero hk (by omega)
  simpa using h

theorem defect_bound {k M : Nat} {b : Word} (hk : 2 ≤ k)
    (h : ∀ x ∈ b, x ≤ M) : Bound (defect k b) (M+k-1) := by
  intro n hn
  apply defect_zero hk
  constructor
  · omega
  · intro j m y _ hj ha _ _ _
    left
    intro hm
    have := h m hm
    omega

theorem defect_high {k : Nat} {b : Word} (hk : 2 ≤ k)
    (hb : b ≠ []) (h : ∀ x ∈ b, k < x) (n : Nat) : defect k b n = 0 := by
  apply defect_zero hk
  constructor
  · intro hn
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil b hb
    apply occ_exclude hx
    have := h x hx
    simp [show x ≠ n by omega]
  · intro j m y _ _ _ hy _ _
    right
    intro hm
    have := h y hm
    omega

theorem defect_poly {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ []) :
    Poly (defect k b) := by
  cases he : b.max? with
  | none => exact False.elim (hb (List.max?_eq_none_iff.mp he))
  | some m => exact ⟨_, defect_bound hk (List.max?_eq_some_iff.mp he).2⟩

theorem count_low {k x : Nat} {b : Word} (hx : x ∈ b) (h : x < k) :
    D k ⊛ counts k b = defect k b := by
  funext n
  simp [defect, ending, occ_small hx h]

theorem count_lift (k : Nat) (b : Word) :
    D k ⊛ counts k (lift k b) = plus (defect k (lift k b)) (delay k (counts k b)) := by
  funext n
  simp [plus, defect, ending, delay, occ_lift, counts]

theorem count_lift_high {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ [])
    (h : ∀ x ∈ b, 0 < x) : D k ⊛ counts k (lift k b) = delay k (counts k b) := by
  have hi : ∀ x ∈ lift k b, k < x := by
    intro x hx
    obtain ⟨y, hy, he⟩ := lift_mem.mp hx
    have := h y hy
    omega
  rw [count_lift]
  funext n
  simp [plus, defect_high hk (lift_ne k hb) hi]

end Bonacci
