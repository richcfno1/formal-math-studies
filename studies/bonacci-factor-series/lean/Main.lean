import Transient
import LongFactors
import Moments

/-! Public statements for arbitrary input and all translate moments. -/

namespace Bonacci

/-- Membership uses at most the first translate of the normalized word. -/
def recognize (k : Nat) (b : Word) : Bool :=
  let u := base k b
  if height k b = 0 then test k u else test k (lift k u)

theorem recognize_correct {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ []) :
    recognize k b = true ↔ Appears k b := by
  obtain ⟨hl, he, _⟩ := normal_form hk hb
  have hn := low_ne hl
  unfold recognize
  cases h : height k b with
  | zero =>
    rw [h, raised_zero] at he
    simpa only [ite_true, he] using test_correct hk hb
  | succ j =>
    rw [h] at he
    have ht := appears_level hk hn j
    rw [he] at ht
    simpa only [Nat.succ_ne_zero, ite_false, test_correct hk (lift_ne k hn)] using ht.symm

/-- Conjecture 1 of Ghareghani, Golafshan, Mohammad-Noori and Sharifani.
The integer polynomial is specified coefficient by coefficient with a degree bound. -/
theorem rationality {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ []) :
    ∃ s : Nat, 0 < s ∧ ∃ p : Series, Bound p (ceilingLetter b + 2*k-2) ∧
      power (D k) s ⊛ counts k b = p :=
  ⟨height k b + 1, by omega, _, uniform_bound hk hb, rfl⟩

theorem denominator {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ [])
    (ha : Appears k b) :
    0 < exponent k b ∧ Exact k (counts k b) (exponent k b) :=
  ⟨(classification hk hb ha).1, top_exact hk (classification hk hb ha).2⟩

/-- Existence at order d, with the lower bound for all signed integer filters. -/
def Shortest (f : Series) (d : Nat) : Prop :=
  (∃ q, Degree q d ∧ Poly (q ⊛ f)) ∧
  (∀ q e, Degree q e → Poly (q ⊛ f) → d ≤ e)

theorem top_shortest {k s : Nat} {f : Series} (hk : 2 ≤ k) (h : Top k f s) :
    Shortest f (s*(k-1)) :=
  ⟨⟨_, power_degree hk s, top_poly hk h⟩, fun _ _ => order_bound hk (top_exact hk h)⟩

theorem optimal_order {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ [])
    (ha : Appears k b) : Shortest (counts k b) (exponent k b * (k-1)) :=
  top_shortest hk (classification hk hb ha).2

theorem moment_orders {k : Nat} (hk : 2 ≤ k) {b : Word} (hl : Low k b)
    (ha : ∃ j, Appears k (raised k b j)) (m : Nat) :
    Exact (k+1) (moment k b m) (m+1) ∧ Shortest (moment k b m) ((m+1)*k) := by
  have ht := moment_top hk hl ha m
  have hk' : 2 ≤ k+1 := by omega
  exact ⟨top_exact hk' ht, top_shortest hk' ht⟩

/-- The sample finite prefix and an overlapping count. -/
theorem sample_word : word 3 4 = [0,1,0,2,0,1,3,0,1,0,2,3,4] ∧
    occ [0,1,0] [0,1,0,1,0] = 2 := by decide

/-- A length-three example outside the downward closure of the language. -/
theorem sample_exception :
    Appears 3 [3,3,4] ∧ ¬ Appears 3 [0,0,1] ∧
      Exact 3 (counts 3 [3,3,4]) 1 ∧ Shortest (counts 3 [3,3,4]) 2 := by
  have ha : Appears 3 [3,3,4] :=
    (recognize_correct (by decide) (by decide)).mp (by decide)
  have hb : ¬ Appears 3 [0,0,1] :=
    fun h => (by decide : recognize 3 [0,0,1] ≠ true)
      ((recognize_correct (by decide) (by decide)).mpr h)
  have hs : exponent 3 [3,3,4] = 1 := by decide
  have ht := (classification (by decide) (by decide) ha).2
  rw [hs] at ht
  exact ⟨ha, hb, top_exact (by decide) ht, top_shortest (by decide) ht⟩

/-- A length-three base with the full denominator at height one. -/
theorem sample_full : Appears 3 [3,4,3] ∧ Shortest (counts 3 [3,4,3]) 4 := by
  have ha : Appears 3 [3,4,3] :=
    (recognize_correct (by decide) (by decide)).mp (by decide)
  have hs : exponent 3 [3,4,3] = 2 := by decide
  have ht := optimal_order (by decide) (by decide) ha
  rw [hs] at ht
  exact ⟨ha, ht⟩

end Bonacci
