import Deletion
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Weighted odd paths

A single recurrence gives the partition function of either arm, starting at
the outer endpoint. Deleting the centre disconnects the two arms.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Shearer

theorem Z_split {V : Type*} [DecidableEq V] {G : SimpleGraph V} (p : V → ℝ)
    {A B : Finset V} (hd : Disjoint A B) (hc : ∀ u ∈ A, ∀ v ∈ B, ¬G.Adj u v) :
    Z G p (A ∪ B) = Z G p A * Z G p B := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp [Z_empty]
    have hA := erase_subset u A
    have hD := (away_sub G (A.erase u) u).trans hA
    have h₁ := ih _ (erase_ssubset hu) (Disjoint.mono_left hA hd)
      (fun v hv => hc v (hA hv))
    have h₂ := ih _ (Finset.ssubset_of_subset_of_ssubset (away_sub G (A.erase u) u) (erase_ssubset hu))
      (Disjoint.mono_left hD hd) (fun v hv => hc v (hD hv))
    have he : away G (A.erase u ∪ B) u = away G (A.erase u) u ∪ B := by
      rw [away, filter_union, filter_true_of_mem (hc u hu), away]
    have hn : u ∉ A.erase u ∪ B := by simp [disjoint_left.mp hd hu]
    have ha := Z_insert G p (notMem_erase u A)
    have hb := Z_insert G p hn
    rw [insert_erase hu] at ha
    rw [← insert_union, insert_erase hu, he, h₁, h₂] at hb
    rw [hb, ha]
    ring

def pathWeight (k : ℕ) (a b d : ℝ) (i : Fin (k+k+1)) : ℝ :=
  if i.val = k then d else if i.val = 0 ∨ i.val = k+k then a else b

def armPoly (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 - a
  | j + 2 => armPoly a b (j + 1) - b * armPoly a b j

/-- `false` starts at the left endpoint, `true` at the right endpoint. -/
def arm (k : ℕ) (b : Bool) (j : ℕ) : Finset (Fin (k+k+1)) :=
  univ.filter fun i => (if b then k+k - i.val else i.val) < j

theorem arm_value (k : ℕ) (b : Bool) (a r d t : ℝ) (j : ℕ) (hj : j ≤ k) :
    Z (pathGraph (k+k+1)) (fun i => t * pathWeight k a r d i) (arm k b j) = armPoly (t*a) (t*r) j := by
  induction j using Nat.twoStepInduction with
  | zero =>
    have h : arm k b 0 = ∅ := by ext; simp [arm]
    rw [h, Z_empty, armPoly]
  | one =>
    let u : Fin (k+k+1) := ⟨if b then k+k else 0, by split <;> omega⟩
    have h : arm k b 1 = insert u ∅ := by
      ext i
      simp only [arm, mem_filter, mem_univ, true_and, mem_insert, notMem_empty, or_false,
        Fin.ext_iff, u]
      split <;> omega
    have hw : pathWeight k a r d u = a := by
      simp only [pathWeight, u]; split_ifs <;> first | rfl | omega
    rw [h, Z_insert _ _ (notMem_empty _)]
    simp [Z_empty, hw, away, armPoly]
  | more j ih ih' =>
    let u : Fin (k+k+1) := ⟨if b then k+k - (j+1) else j+1, by split <;> omega⟩
    have h : arm k b (j+2) = insert u (arm k b (j+1)) := by
      ext i
      cases b <;> simp [arm, u, Fin.ext_iff] <;> omega
    have hn : u ∉ arm k b (j+1) := by
      simp only [arm, mem_filter, mem_univ, true_and, u]; split <;> omega
    have hw : pathWeight k a r d u = r := by
      have hv : u.val = if b then k+k - (j+1) else j+1 := rfl
      split at hv <;> rw [pathWeight, ite_eq_right (by omega), ite_eq_right (by omega)]
    have ha : away (pathGraph (k+k+1)) (arm k b (j+1)) u = arm k b j := by
      ext i
      cases b <;> simp [away, arm, u, pathGraph_adj] <;> omega
    rw [h, Z_insert _ _ hn, hw, ha, ih (by omega), ih' (by omega), armPoly.eq_3]

theorem both_arms (k : ℕ) (a r d t : ℝ) (j : ℕ) (hj : j ≤ k) :
    Z (pathGraph (k+k+1)) (fun i => t * pathWeight k a r d i)
      (arm k false j ∪ arm k true j) = (armPoly (t*a) (t*r) j)^2 := by
  have hd : Disjoint (arm k false j) (arm k true j) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp [arm] at hi hi'
    omega
  have he : ∀ x ∈ arm k false j, ∀ y ∈ arm k true j, ¬(pathGraph (k+k+1)).Adj x y := by
    intro x hx y hy
    simp [arm] at hx hy
    rw [pathGraph_adj]
    omega
  rw [Z_split _ hd he, arm_value _ _ _ _ _ _ _ hj, arm_value _ _ _ _ _ _ _ hj, sq]

theorem path_factor {k : ℕ} (hk : 0 < k) (a b d t : ℝ) :
    Z (pathGraph (k+k+1)) (fun i => t * pathWeight k a b d i) univ =
      armPoly (t*a) (t*b) k ^ 2 - t * d * armPoly (t*a) (t*b) (k - 1) ^ 2 := by
  let c : Fin (k+k+1) := ⟨k, by omega⟩
  have h : univ = insert c (arm k false k ∪ arm k true k) := by
    ext i
    simp [arm, c, Fin.ext_iff]
    omega
  have hn : c ∉ arm k false k ∪ arm k true k := by
    simp [arm, c]
  have hw : pathWeight k a b d c = d := by simp [pathWeight, c]
  have ha : away (pathGraph (k+k+1)) (arm k false k ∪ arm k true k) c =
      arm k false (k-1) ∪ arm k true (k-1) := by
    ext i
    simp [away, arm, c, pathGraph_adj]
    omega
  rw [h, Z_insert _ _ hn, hw, ha, both_arms _ _ _ _ _ _ le_rfl, both_arms _ _ _ _ _ _ (Nat.sub_le _ _)]

theorem path_length {n : ℕ} {u v : Fin (n+1)} (p : (pathGraph (n+1)).Walk u v) :
    v.val ≤ u.val + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.length_cons]
    rw [pathGraph_adj] at h
    omega

theorem path_diameter (n : ℕ) :
    (∀ u v, (pathGraph (n+1)).dist u v ≤ n) ∧
    (pathGraph (n+1)).dist 0 (Fin.last n) = n := by
  have hc := connected_pathGraph_add_one n
  have upper (u v : Fin (n+1)) : (pathGraph (n+1)).dist u v ≤ n := by
    obtain ⟨p, hp, h⟩ := hc.exists_path_of_dist u v
    have hlen := hp.support_nodup.length_le_card
    rw [Walk.length_support, h, Fintype.card_fin] at hlen
    exact Nat.le_of_succ_le_succ hlen
  refine ⟨upper, le_antisymm (upper _ _) ?_⟩
  obtain ⟨p, h⟩ := hc.exists_walk_length_eq_dist 0 (Fin.last n)
  simpa [h] using path_length p

end Shearer
