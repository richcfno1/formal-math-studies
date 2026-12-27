import Deletion

/-!
# Propagation of a two-vertex determinant

The extension quotient has a positive denominator on every interior set.
Its numerator can have either sign. A strict decrease along an edge propagates
through a path even if the graph has edges outside the path.
-/

open Finset
noncomputable section
namespace Shearer

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {p : V → ℝ} {S : Finset V} {u v w : V}

/-- An edge, or a first step into the available interior followed by a route
that cannot use that same vertex again as an intermediate vertex. -/
inductive Route (G : SimpleGraph V) : Finset V → V → V → ℕ → Prop
  | edge {S : Finset V} {u v : V} (h : G.Adj u v) : Route G S u v 1
  | step {S : Finset V} {u v w : V} {d : ℕ} (hw : w ∈ S) (h : G.Adj u w)
      (ht : Route G (S.erase w) w v d) : Route G S u v (d + 1)

def extendQuot (G : SimpleGraph V) (p : V → ℝ) (S : Finset V) (v : V) : ℝ :=
  Z G p (insert v S) / Z G p S

def crossGap (G : SimpleGraph V) (p : V → ℝ) (S : Finset V) (u v : V) : ℝ :=
  Z G p (insert u S) * Z G p (insert v S) - Z G p S * Z G p (insert u (insert v S))

theorem cross_edge (hu : u ∉ S) (hv : v ∉ S) (he : G.Adj u v) :
    crossGap G p S u v =
      (p u * p v) * (Z G p (away G S u) * Z G p (away G S v)) := by
  have hne : u ∉ insert v S := by simp [he.ne, hu]
  have h : away G (insert v S) u = away G S u := by
    classical
    simp [away, filter_insert, he]
  unfold crossGap
  rw [Z_insert G p hne, h, Z_insert G p hu, Z_insert G p hv]
  ring

theorem cross_nonedge (hS : Interior G p S) (hu : u ∉ S) (hne : u ≠ v)
    (he : ¬G.Adj u v) :
    crossGap G p S u v =
      p u * (Z G p (away G S u) * Z G p S) *
        (extendQuot G p (away G S u) v - extendQuot G p S v) := by
  have hnv : u ∉ insert v S := by simp [hne, hu]
  have h : away G (insert v S) u = insert v (away G S u) := by
    classical
    simp [away, filter_insert, he]
  have hs := hS S Subset.rfl
  have ha := hS (away G S u) (away_sub _ _ _)
  unfold crossGap extendQuot
  rw [Z_insert G p hnv, h, Z_insert G p hu]
  field_simp
  ring

theorem cross_quot (hs : 0 < Z G p S) (hu : 0 < Z G p (insert u S)) :
    crossGap G p S u v = Z G p S * Z G p (insert u S) *
      (extendQuot G p S v - extendQuot G p (insert u S) v) := by
  unfold crossGap extendQuot
  rw [insert_comm u v S]
  field_simp

/-- Antitonicity requires positivity only inside the larger set. -/
theorem extend_anti {T : Finset V} (hp : ∀ i, 0 ≤ p i)
    (hS : Interior G p S) (hv : v ∉ S) (h : T ⊆ S) :
    extendQuot G p S v ≤ extendQuot G p T v := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases hEq : T = S
    · rw [hEq]
    obtain ⟨u, hu, hut⟩ := (ssubset_iff_of_subset h).mp (ssubset_of_subset_of_ne h hEq)
    have hs : Interior G p (S.erase u) :=
      fun A hA => hS A (hA.trans (erase_subset _ _))
    have hv' : v ∉ S.erase u := fun h' => hv (erase_subset _ _ h')
    have hZ := hS S Subset.rfl
    have hz := hs _ Subset.rfl
    have hd : 0 ≤ crossGap G p (S.erase u) u v := by
      by_cases he : G.Adj u v
      · rw [cross_edge (notMem_erase _ _) hv' he]
        exact mul_nonneg (mul_nonneg (hp u) (hp v)) (mul_nonneg
          (hs _ (away_sub _ _ _)).le (hs _ (away_sub _ _ _)).le)
      · rw [cross_nonedge hs (notMem_erase _ _) (ne_of_mem_of_not_mem hu hv) he]
        exact mul_nonneg (mul_nonneg (hp u) (mul_nonneg (hs _ (away_sub _ _ _)).le hz.le))
          (sub_nonneg.mpr (ih _ (erase_ssubset hu) hs hv' (away_sub _ _ _)))
    rw [cross_quot hz (by rwa [insert_erase hu]), insert_erase hu] at hd
    exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right hd (mul_pos hz hZ))).trans
      (ih _ (erase_ssubset hu) hs hv' (subset_erase.mpr ⟨h, hut⟩))

/-- Move the first endpoint one step into the set. The factor lost is at
most the reciprocal of the activity at the discarded endpoint. -/
theorem cross_step (hp : ∀ i, 0 ≤ p i) (hS : Interior G p S) (hu : u ∉ S)
    (hv : v ∉ S) (hne : u ≠ v) (he : ¬G.Adj u v) (hw : w ∈ S) (hew : G.Adj u w) :
    p u * crossGap G p (S.erase w) w v ≤ crossGap G p S u v := by
  classical
  have ht : Interior G p (S.erase w) := fun _ ht => hS _ (ht.trans (erase_subset _ _))
  have ha : away G S u ⊆ S.erase w :=
    subset_erase.mpr ⟨away_sub _ _ _, fun h => (mem_filter.mp h).2 hew⟩
  have hmove := extend_anti hp ht (fun h => hv (erase_subset _ _ h)) ha
  have hZ := hS S Subset.rfl
  have hz := ht _ Subset.rfl
  have hanti := Z_anti hp (fun t hs => (ht t hs).le) ha
  rw [cross_nonedge hS hu hne he, cross_quot hz (by rwa [insert_erase hw]), insert_erase hw,
    ← mul_assoc]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hanti hZ.le) (hp u))
    (sub_le_sub hmove le_rfl)
    (sub_nonneg.mpr (extend_anti hp hS hv (erase_subset _ _)))
    (mul_nonneg (hp u) (mul_nonneg (hz.le.trans hanti) hZ.le))

theorem cross_edge_bound {m : ℝ} (hm : 0 < m) (hp : ∀ i, m ≤ p i)
    (hS : Interior G p S) (hu : u ∉ S) (hv : v ∉ S) (he : G.Adj u v) :
    m ^ 2 * (Z G p S) ^ 2 ≤ crossGap G p S u v := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => hm.le.trans (hp i)
  have hcl : Closed G p S := fun t hs => (hS t hs).le
  have hz := hcl S Subset.rfl
  rw [cross_edge hu hv he, sq, sq]
  exact mul_le_mul (mul_le_mul (hp _) (hp _) hm.le (hp0 _))
    (mul_le_mul (Z_anti hp0 hcl (away_sub _ _ _)) (Z_anti hp0 hcl (away_sub _ _ _))
      hz (hcl _ (away_sub _ _ _))) (mul_nonneg hz hz) (mul_nonneg (hp0 _) (hp0 _))

/-- Lower bound for the determinant before discarding the joint term. -/
theorem cross_route {m : ℝ} {D : ℕ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hp : ∀ i, m ≤ p i) (hS : Interior G p S) (hu : u ∉ S) (hv : v ∉ S)
    (hne : u ≠ v) (hpath : Route G S u v D) :
    m ^ (D + 1) * (Z G p S) ^ 2 ≤ crossGap G p S u v := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => hm.le.trans (hp i)
  induction hpath with
  | edge he => exact cross_edge_bound hm hp hS hu hv he
  | @step S u v w d hw hew _ ih =>
    by_cases he : G.Adj u v
    · exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hm.le hm1 (show 2 ≤ d + 1 + 1 by omega)) (sq_nonneg _)).trans
        (cross_edge_bound hm hp hS hu hv he)
    have hcl : Closed G p S := fun t hs => (hS t hs).le
    have hr := ih (fun t hs => hS t (hs.trans (erase_subset _ _))) (notMem_erase _ _)
      (fun h => hv (erase_subset _ _ h)) (ne_of_mem_of_not_mem hw hv)
    refine le_trans ?_ (cross_step hp0 hS hu hv hne he hw hew)
    rw [pow_succ m (d + 1), mul_comm _ m, mul_assoc]
    exact mul_le_mul (hp u) (le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hcl S Subset.rfl) (Z_anti hp0 hcl (erase_subset _ _)) 2)
      (pow_nonneg hm.le _)) hr) (by positivity) (hp0 u)

theorem pair_bound {m : ℝ} {D : ℕ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hp : ∀ i, m ≤ p i) (hS : Interior G p S) (hu : u ∉ S) (hv : v ∉ S)
    (hne : u ≠ v) (hcl : 0 ≤ Z G p (insert u (insert v S))) (hpath : Route G S u v D) :
    m ^ (D + 1) * (Z G p S) ^ 2 ≤ Z G p (insert u S) * Z G p (insert v S) := by
  exact (cross_route hm hm1 hp hS hu hv hne hpath).trans
    (sub_le_self _ (mul_nonneg (hS S Subset.rfl).le hcl))

end Shearer
