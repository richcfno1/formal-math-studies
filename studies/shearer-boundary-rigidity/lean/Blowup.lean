import Deletion
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.BigOperators

/-!
# Substitution by cliques

The weight on a base vertex equals the sum of the weights present in
its clique. The identity holds on every induced subgraph of the blowup,
including partially deleted fibers.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Shearer
variable {V : Type*} {G : SimpleGraph V} {s : V → ℕ}

def blow (G : SimpleGraph V) (s : V → ℕ) : SimpleGraph (Σ i, Fin (s i)) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A choice of representatives can match two prescribed vertices in different cliques. -/
theorem blow_lift (G : SimpleGraph V) (hs : ∀ i, 0 < s i)
    {x y : Σ i, Fin (s i)} (hxy : x.1 ≠ y.1) :
    ∃ f : G →g blow G s, f x.1 = x ∧ f y.1 = y := by
  let a (i : V) : Σ i, Fin (s i) := if i = x.1 then x else if i = y.1 then y else ⟨i, ⟨0, hs i⟩⟩
  have ha (i : V) : (a i).1 = i := by
    unfold a
    split_ifs with h h'
    · exact h.symm
    · exact h'.symm
    · rfl
  have he : ∀ ⦃i j : V⦄, G.Adj i j → (blow G s).Adj (a i) (a j) := by
    intro i j hij
    have had : G.Adj (a i).1 (a j).1 := by rw [ha, ha]; exact hij
    exact ⟨fun h => had.ne (congrArg Sigma.fst h), Or.inr had⟩
  refine ⟨⟨a, @he⟩, ?_, ?_⟩
  · change a x.1 = x
    simp [a]
  · change a y.1 = y
    simp [a, hxy.symm]

theorem blow_connected (hc : G.Connected) (hs : ∀ i, 0 < s i) : (blow G s).Connected := by
  have : Nonempty (Σ i, Fin (s i)) := hc.nonempty.elim fun i => ⟨⟨i, ⟨0, hs i⟩⟩⟩
  constructor
  intro x y
  by_cases h : x.1 = y.1
  · by_cases he : x = y
    · exact he ▸ Reachable.rfl
    exact SimpleGraph.Adj.reachable ⟨he, Or.inl h⟩
  obtain ⟨f, hx, hy⟩ := blow_lift G hs h
  simpa only [hx, hy] using (hc x.1 y.1).map f

theorem blow_dist (hc : G.Connected) (hs : ∀ i, 0 < s i) (x y : Σ i, Fin (s i)) :
    (blow G s).dist x y ≤ max 1 (G.dist x.1 y.1) := by
  by_cases h : x.1 = y.1
  · by_cases he : x = y
    · simp [he]
    have had : (blow G s).Adj x y := ⟨he, Or.inl h⟩
    exact (SimpleGraph.dist_le had.toWalk).trans (le_max_left _ _)
  obtain ⟨f, hx, hy⟩ := blow_lift G hs h
  have hb := f.dist_le (hc x.1 y.1)
  rw [hx, hy] at hb
  exact hb.trans (le_max_right _ _)

/-- Projection collapses edges inside a fiber, so the distance between
projected endpoints cannot exceed the distance in the blowup. -/
theorem blow_dist_lower (hc : G.Connected) (hs : ∀ i, 0 < s i) (x y : Σ i, Fin (s i)) :
    G.dist x.1 y.1 ≤ (blow G s).dist x y := by
  obtain ⟨w, hw⟩ := (blow_connected hc hs).exists_walk_length_eq_dist x y
  rw [← hw]
  clear hw
  induction w with
  | nil => simp
  | @cons x z y e w ih =>
    rw [Walk.length_cons, Nat.add_comm]
    refine hc.dist_triangle.trans (Nat.add_le_add ?_ ih)
    rcases e.2 with he | he
    · simp [he]
    exact SimpleGraph.dist_le he.toWalk

theorem blow_card_eq [Fintype V] (s : V → ℕ) :
    Fintype.card (Σ i, Fin (s i)) = ∑ i, s i := by
  simp only [Fintype.card_sigma, Fintype.card_fin]

theorem blow_card [Fintype V] {B : ℕ} (hs : ∀ i, s i ≤ B) :
    Fintype.card (Σ i, Fin (s i)) ≤ B * Fintype.card V := by
  rw [blow_card_eq]
  refine le_trans (sum_le_sum (s := univ) (fun i _ => hs i)) ?_
  simp [mul_comm]

variable {R : Type*} [CommRing R]

theorem Z_on_set {p q : V → R} {T : Finset V} (he : ∀ i ∈ T, p i = q i) :
    Z G p T = Z G q T := by
  unfold Z
  refine sum_congr rfl fun I hI => ?_
  split
  · exact prod_congr rfl fun i hi => congrArg Neg.neg (he i (mem_powerset.mp hI hi))
  · rfl

def fiberWeight [DecidableEq V] (w : (Σ i, Fin (s i)) → R)
    (U : Finset (Σ i, Fin (s i))) (i : V) : R :=
  ∑ x ∈ U, if x.1 = i then w x else 0

theorem blow_restrict [DecidableEq V] (G : SimpleGraph V) (w : (Σ i, Fin (s i)) → R)
    (U : Finset (Σ i, Fin (s i))) (T : Finset V) (h : ∀ x ∈ U, x.1 ∈ T) :
    Z (blow G s) w U = Z G (fiberWeight w U) T := by
  induction U using Finset.strongInductionOn generalizing T with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with hem | ⟨x, hx⟩
    · subst U
      rw [Z_empty]
      clear h ih
      induction T using Finset.induction_on with
      | empty => rw [Z_empty]
      | insert i T hi ih =>
        rw [Z_insert G _ hi, ← ih]
        simp only [fiberWeight, sum_empty, zero_mul, sub_zero]
    let A := U.erase x
    let B := away (blow G s) A x
    let C := T.erase x.1
    let D := away G C x.1
    have hA : A ⊂ U := erase_ssubset hx
    have hB : B ⊂ U := Finset.ssubset_of_subset_of_ssubset (away_sub _ _ _) hA
    have hXA : x ∉ A := notMem_erase _ _
    have hXT := h x hx
    have hAD : ∀ y ∈ B, y.1 ∈ D := by
      intro y hy
      obtain ⟨ha, hb⟩ := mem_filter.mp hy
      have hxy : x ≠ y := fun he => hXA (he ▸ ha)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun he => hb ⟨hxy, Or.inl he.symm⟩,
        h y (hB.1 hy)⟩, fun e => hb ⟨hxy, Or.inr e⟩⟩
    have ha := ih A hA T (fun y hy => h y (hA.1 hy))
    have hb := ih B hB D hAD
    have hsmall : Z G (fiberWeight w B) D = Z G (fiberWeight w A) D := by
      refine Z_on_set fun i hi => sum_subset (away_sub (blow G s) A x) ?_
      intro y hy hyn
      apply ite_eq_right
      intro he
      apply hyn
      refine mem_filter.mpr ⟨hy, fun e => ?_⟩
      obtain ⟨hc, hd⟩ := mem_filter.mp hi
      rcases e.2 with huv | huv
      · exact (mem_erase.mp hc).1 (he.symm.trans huv.symm)
      · exact hd (he ▸ huv)
    have hfixed (i : V) (hi : i ∈ C) : fiberWeight w U i = fiberWeight w A i := by
      have he := (mem_erase.mp hi).1.symm
      change fiberWeight w U i = fiberWeight w (U.erase x) i
      unfold fiberWeight
      rw [← add_sum_erase U _ hx, ite_eq_right he, zero_add]
    have hmove : fiberWeight w U x.1 = w x + fiberWeight w A x.1 := by
      change fiberWeight w U x.1 = w x + fiberWeight w (U.erase x) x.1
      unfold fiberWeight
      rw [← add_sum_erase U _ hx, ite_eq_left rfl]
    have hU := Z_insert (blow G s) w hXA
    rw [show insert x A = U from insert_erase hx, ha, hb, hsmall] at hU
    have hT (p : V → R) := Z_insert G p (notMem_erase x.1 T)
    simp only [insert_erase hXT] at hT
    rw [hU, hT (fiberWeight w A), hT (fiberWeight w U), hmove, Z_on_set (G := G) hfixed,
      Z_on_set (G := G) (T := D) (fun i hi => hfixed i (away_sub _ _ _ hi))]
    unfold D C
    ring

theorem blow_const [Fintype V] (G : SimpleGraph V) (s : V → ℕ) (t : R) :
    Z (blow G s) (fun _ => t) univ = Z G (fun i => t * (s i : R)) univ := by
  rw [blow_restrict G _ _ univ (fun _ _ => mem_univ _)]
  refine Z_on_set fun i _ => ?_
  rw [fiberWeight, Fintype.sum_sigma, sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji
    simp [hji]
  · simp

theorem blow_Z [Fintype V] (G : SimpleGraph V) (s : V → ℕ) (t : ℝ) :
    Z (blow G s) (fun _ => t) univ = Z G (fun i => t * (s i : ℝ)) univ :=
  blow_const G s t

end Shearer
