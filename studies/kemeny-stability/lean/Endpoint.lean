import Bypass
import Domain

/-!
# The endpoint with no supported tour

Split a vertex of a cycle into two copies, chosen at random from their
common predecessor. Every deterministic realization misses a different
copy from the cycle, yet their union is strongly connected.
-/

namespace Kemeny

open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {f : V → V} {i j : V}
    {P : V → V → ℝ} {p : ℝ}

/-- Changing the outgoing edge of a vertex with no incoming edge leaves
the roots unchanged provided the new edge also avoids this vertex. -/
theorem change_leaf (h : ∀ x, f x ≠ i) (hj : j ≠ i) :
    roots (change f i j) = roots f := by
  have excludes (x : V) : change f i j x ≠ i := by
    by_cases hx : x = i
    · simpa [hx] using hj
    · rw [change_ne hx]
      exact h _
  ext y
  rw [root_closed_iff, root_closed_iff]
  constructor
  · intro hy T ht hc
    obtain ⟨x, hx⟩ := ht
    have he := mem_erase.mpr ⟨h x, hc _ hx⟩
    have hz : y ∈ T.erase i := by
      refine hy _ ⟨f x, he⟩ ?_
      intro z hz
      rw [change_ne (mem_erase.mp hz).1]
      exact mem_erase.mpr ⟨h z, hc z (mem_erase.mp hz).2⟩
    exact (mem_erase.mp hz).2
  · intro hy T ht hc
    obtain ⟨x, hx⟩ := ht
    have he := mem_erase.mpr ⟨excludes x, hc _ hx⟩
    have hz : y ∈ T.erase i := by
      refine hy _ ⟨_, he⟩ ?_
      intro z hz
      rw [← change_ne (mem_erase.mp hz).1 f j]
      exact mem_erase.mpr ⟨excludes z, hc z (mem_erase.mp hz).2⟩
    exact (mem_erase.mp hz).2

/-- In the cyclic order `i, f i, f (f i), ...`, the successors of the
middle two vertices are made equal. Redirecting the edge out of `i`
then switches which of these two vertices is omitted. -/
theorem twin_roots (hf : Tour f) (i : V) (hn : 3 ≤ Fintype.card V) :
    roots (change (change f (f i) (f (f (f i)))) i (f (f i))) = univ.erase (f i) := by
  have hk := bypass_ne hf i (by omega)
  have hi : f i ≠ i := fun e => hk (congrArg f e)
  have hw : f (f i) ≠ i := by
    intro e
    have hs : (univ : Finset V) ⊆ {i, f i} := by
      intro y hy
      apply root_closed_iff.mp (hf.symm ▸ hy) _ (insert_nonempty ..)
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [e]
    have hcard := card_le_card hs
    rw [card_univ, card_pair hi.symm] at hcard
    omega
  have avoid (x : V) : change f i (f (f i)) x ≠ f i := by
    by_cases hx : x = i
    · simpa [hx] using hk
    · rw [change_ne hx]
      exact hf.bijective.1.ne hx
  rw [change, change, Function.update_comm hi]
  exact (change_leaf avoid (hf.bijective.1.ne hw)).trans (bypass_roots hf i (by omega))

/-- If all positive-weight maps have exactly one missing root, the excess
is one and every tour contains a forbidden edge. -/
theorem single_missing (hn : 2 ≤ Fintype.card V) (hd : 0 < oneMass P)
    (h : ∀ g : V → V, (∀ x, P x (g x) ≠ 0) → (roots g).card + 1 = Fintype.card V) :
    excess P = 1 ∧ ∀ g, Tour g → ∃ x, P x (g x) = 0 := by
  constructor
  · have he : twoMass P = Fintype.card V * oneMass P := by
      rw [twoMass, oneMass, mul_sum]
      refine sum_congr rfl fun g _ => ?_
      by_cases hw : wt P g = 0
      · simp [hw]
      have hs := h g fun x => prod_ne_zero_iff.mp hw x (mem_univ _)
      have hr : (roots g).Nonempty := by
        rw [← card_pos]
        omega
      have hr' : (roots g).card + 1 = (Fintype.card V : ℝ) := by exact_mod_cast hs
      rw [pairs_eq hr, ← hr']
      ring
    rw [excess, he, mul_div_cancel_right₀ _ hd.ne']
    ring
  · intro g hg
    by_contra! he
    have hc := h g he
    rw [show roots g = univ from hg, card_univ] at hc
    omega

/-- Select the second twin with probability `p`, keeping all other rows
deterministic. The input `f` is the original tour before merging successors. -/
def twins (f : V → V) (i : V) (p : ℝ) (x y : V) : ℝ :=
  let a := change f (f i) (f (f (f i)))
  (if a x = y then 1 - p else 0) + (if change a i (f (f i)) x = y then p else 0)

theorem twins_endpoint (hf : Tour f) (i : V) (hn : 3 ≤ Fintype.card V)
    (hp : 0 < p) (h1 : p < 1) :
    Law (twins f i p) ∧ Irreducible (twins f i p) ∧ excess (twins f i p) = 1 ∧
      (∀ g, Tour g → ∃ x, twins f i p x (g x) = 0) ∧ twins f i p i (f (f i)) = p := by
  let a := change f (f i) (f (f (f i)))
  let b := change a i (f (f i))
  let Q := twins f i p
  have defQ (x y : V) : Q x y =
      (if a x = y then 1 - p else 0) + (if b x = y then p else 0) := rfl
  have hk := bypass_ne hf i (by omega)
  have hi : f i ≠ i := fun e => hk (congrArg f e)
  have ha : roots a = univ.erase (f (f i)) := bypass_roots hf (f i) (by omega)
  have hb : roots b = univ.erase (f i) := twin_roots hf i hn
  have hQ : Law Q := by
    constructor
    · intro x y
      rw [defQ]
      apply add_nonneg <;> split <;> linarith
    · intro x
      simp [defQ, sum_add_distrib]
  have hir : Irreducible Q := by
    intro x y
    have witness : ∃ g, y ∈ roots g ∧ ∀ z, 0 < Q z (g z) := by
      by_cases hy : y = f i
      · refine ⟨a, by rw [ha]; simp [hy, hk.symm], fun z => ?_⟩
        rw [defQ, ite_eq_left rfl]
        split <;> linarith
      · refine ⟨b, by rw [hb]; simp [hy], fun z => ?_⟩
        rw [defQ, ite_eq_left rfl]
        split <;> linarith
    obtain ⟨g, hg, hpos⟩ := witness
    obtain ⟨k, hk'⟩ := hits_iff_iterate.mp (mem_roots.mp hg) x
    exact mem_singleton.mp hk' ▸ support_iterate hpos x k
  have : Nonempty V := ⟨i⟩
  have hcase (g : V → V) (hw : ∀ x, Q x (g x) ≠ 0) :
      (roots g).card + 1 = Fintype.card V := by
    have choices (x : V) : a x = g x ∨ b x = g x := by
      by_contra! he
      exact hw x (by rw [defQ, ite_eq_right he.1, ite_eq_right he.2, add_zero])
    have same (x : V) (hx : x ≠ i) : b x = a x := change_ne hx _ _
    have hor : g = a ∨ g = b := by
      rcases choices i with he | he
      · left
        funext x
        by_cases hx : x = i
        · exact hx.symm ▸ he.symm
        · simpa [same x hx, eq_comm] using choices x
      · right
        funext x
        by_cases hx : x = i
        · exact hx.symm ▸ he.symm
        · simpa [same x hx, eq_comm] using choices x
    rcases hor with rfl | rfl
    · rw [ha, card_erase_add_one (mem_univ _), card_univ]
    · rw [hb, card_erase_add_one (mem_univ _), card_univ]
  obtain ⟨he, hno⟩ := single_missing (by omega) (hir.oneMass_pos hQ) hcase
  refine ⟨hQ, hir, he, hno, ?_⟩
  change Q i _ = p
  rw [defQ]
  simp [b, a, change_ne hi.symm, hk.symm]

theorem endpoint (n : ℕ) (hn : 3 ≤ n) (p : ℝ) (hp : 0 < p) (h1 : p < 1) :
    ∃ P : Fin n → Fin n → ℝ, Law P ∧ Irreducible P ∧ excess P = 1 ∧
      (∀ f, Tour f → ∃ i, P i (f i) = 0) ∧ ∃ i j, P i j = p := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f, hf⟩ := fin_tour n
  obtain ⟨hl, hi, he, ht, hq⟩ := twins_endpoint hf 0 (by simpa using hn) hp h1
  exact ⟨_, hl, hi, he, ht, 0, _, hq⟩

end
end Kemeny
