import Box
import Comparison
import Detector
import RangeContinuity
import Suffix

noncomputable section
namespace Prony
open Finset

variable {n : ℕ} {x a v : Fin n → ℝ} {m p q : ℕ → ℝ} {L U : ℝ}

variable {y b : Fin n → ℝ} {d : ℕ → ℝ}

/-- Unobserved moments need not agree. -/
theorem rule_unique (hL : 0 ≤ L) (hx : Rule L U m x a) (hy : Rule L U p y b)
    (he : ∀ k, k < 2*n → m k = p k) : x = y ∧ a = b := by
  have hxy : x = y := by
    funext i
    apply le_antisymm (node_le hL hx hy _ i) (node_le hL hy hx _ i) <;>
      intro k hk <;> rw [he k hk]
  subst y
  have hb : Rule L U m x b :=
    { hy with exactness := fun k hk => (he k hk).trans (hy.exactness k hk) }
  exact ⟨rfl, masses_unique hx hb⟩

theorem interleaved (hL : 0 ≤ L) (hx : Rule L U m x a) (hy : Rule L U p y b)
    (h : Alt n m p) (hd : ∃ k, k < 2*n ∧ m k ≠ p k) :
    (∀ i, x i < y i) ∧ (∀ i j, i < j → y i < x j) ∧
    ∀ i, (∑ j ∈ Ioi i, a j) < (∑ j ∈ Ici i, b j) ∧
      (0 < i.val → (∑ j ∈ Ici i, b j) < ∑ j ∈ Ici i, a j) := by
  have hu := node_lt hL hx hy h hd
  have hv := node_gap hL hx hy h hd
  exact ⟨hu, hv, Suffix.sandwich hx hy hL h hd hu hv⟩

theorem separated (hL : 0 ≤ L) (hx : Rule L U m x a) (hy : Rule L U p y b)
    (h : Alt n m p) (i j : Fin n) (hij : i < j) : y i < x j := by
  by_cases hd : ∃ k, k < 2*n ∧ m k ≠ p k
  · exact node_gap hL hx hy h hd i j hij
  push Not at hd
  rw [← (rule_unique hL hx hy hd).1]
  exact hx.mono hij

def tail (a : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j ∈ Ici i, a j

theorem tail_antitone (hL : 0 ≤ L) (hx : Rule L U m x a) (hy : Rule L U p y b)
    (h : Alt n m p) (i : Fin n) : tail b i ≤ tail a i := by
  by_cases hi : 0 < i.val
  · by_cases hd : ∃ k, k < 2*n ∧ m k ≠ p k
    · exact (((interleaved hL hx hy h hd).2.2 i).2 hi).le
    push Not at hd
    rw [(rule_unique hL hx hy hd).2]
  have hh : (Ici i) = univ := by
    ext j
    simp only [mem_Ici, mem_univ, iff_true, Fin.le_def]
    omega
  have hk : 0 < 2*n := by omega
  have h₀ := h 0 hk
  simpa [tail, hh, hx.exactness 0 hk, hy.exactness 0 hk] using h₀

/-- A statistic increasing in the alternating order has its full range on
the segment between the two distinguished corners. -/
theorem projection (hn : 0 < n) (hL : 0 ≤ L)
    (hd : ∀ k, k < 2*n → 0 ≤ d k) (hr : Robust n L U m d)
    (hx : Rule L U (low m d) x a) (hy : Rule L U (high m d) y b)
    (f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (hf : Continuous (Function.uncurry f))
    (hmono : ∀ {r s : ℕ → ℝ} {u c v g : Fin n → ℝ}, Rule L U r u c →
      Rule L U s v g → Alt n r s → f u c ≤ f v g) (z : ℝ) :
    (∃ (p : ℕ → ℝ) (u c : Fin n → ℝ), Box n m d p ∧ Rule L U p u c ∧ f u c = z) ↔ f x a ≤ z ∧ z ≤ f y b := by
  constructor
  · rintro ⟨p, u, c, hp, hu, rfl⟩
    exact ⟨hmono hx hu (box_alt.mp hp).1, hmono hu hy (box_alt.mp hp).2⟩
  · rintro ⟨hl, hu⟩
    obtain ⟨t, ht, u, c, hc, hz⟩ := statistic_range hx hy
      (fun _ _ _ _ _ H G => (rule_unique hL H G (fun _ _ => rfl)).1)
      (fun _ ht => hr _ (segment_mem hd m ht)) hn f hf hl hu
    exact ⟨_, u, c, segment_mem hd m ht, hc, hz⟩

theorem node_interval (hL : 0 ≤ L)
    (hd : ∀ k, k < 2*n → 0 ≤ d k) (hr : Robust n L U m d)
    (hx : Rule L U (low m d) x a) (hy : Rule L U (high m d) y b)
    (i : Fin n) (z : ℝ) :
    (∃ (p : ℕ → ℝ) (u c : Fin n → ℝ), Box n m d p ∧ Rule L U p u c ∧ u i = z) ↔ x i ≤ z ∧ z ≤ y i :=
  projection (Nat.zero_lt_of_lt i.isLt) hL hd hr hx hy (fun u _ => u i)
    (by unfold Function.uncurry; fun_prop) (fun h g ho => node_le hL h g ho i) z

theorem tail_interval (hL : 0 ≤ L)
    (hd : ∀ k, k < 2*n → 0 ≤ d k) (hr : Robust n L U m d)
    (hx : Rule L U (low m d) x a) (hy : Rule L U (high m d) y b)
    (i : Fin n) (z : ℝ) :
    (∃ (p : ℕ → ℝ) (u c : Fin n → ℝ), Box n m d p ∧ Rule L U p u c ∧ tail c i = z) ↔
      tail b i ≤ z ∧ z ≤ tail a i := by
  have hh := projection (Nat.zero_lt_of_lt i.isLt) hL hd hr hx hy (fun _ c => -tail c i)
    (by unfold Function.uncurry tail; fun_prop)
    (fun h g ho => neg_le_neg (tail_antitone hL h g ho i)) (-z)
  simpa only [neg_inj, neg_le_neg_iff, and_comm] using hh

/-- Membership of a candidate in some support compatible with the data. -/
def Hit (n : ℕ) (L U : ℝ) (m d : ℕ → ℝ) (z : ℝ) : Prop :=
  ∃ (p : ℕ → ℝ) (u c : Fin n → ℝ) (i : Fin n), Box n m d p ∧ Rule L U p u c ∧ u i = z

theorem support_test (hL : 0 ≤ L) (hd : ∀ k, k < 2*n → 0 ≤ d k)
    (hr : Robust n L U m d) (z : ℝ) :
    Hit n L U m d z ↔
      (momentMatrix n (lower z (low m d))).det *
        (momentMatrix n (lower z (high m d))).det ≤ 0 := by
  obtain ⟨x, a, hx⟩ := hr _ (corner_mem hd m).1
  obtain ⟨y, b, hy⟩ := hr _ (corner_mem hd m).2
  have h := (box_alt.mp (corner_mem hd m).1).2
  rw [detect hx hy (node_le hL hx hy h) (separated hL hx hy h)]
  constructor
  · rintro ⟨p, u, c, i, hp, hc, hi⟩
    exact ⟨i, (node_interval hL hd hr hx hy i z).mp ⟨p, u, c, hp, hc, hi⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨p, u, c, hp, hc, hz⟩ := (node_interval hL hd hr hx hy i z).mpr hi
    exact ⟨p, u, c, i, hp, hc, hz⟩

end Prony
