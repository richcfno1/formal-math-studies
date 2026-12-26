import Moments
import Reach

/-!
# When the forest denominator is positive

The support need only have a vertex reachable from all others. Distances
in the support give a single simultaneous choice of successors leading to
that vertex, even when the support is not strongly connected.
-/

namespace Kemeny

open Finset Relation

variable {V : Type} {P : V → V → ℝ} {f : V → V}

/-- Strong connectivity of the positive transition graph. -/
def Irreducible (P : V → V → ℝ) : Prop :=
  ∀ i j, ReflTransGen (fun x y => 0 < P x y) i j

theorem support_iterate (h : ∀ i, 0 < P i (f i)) (i : V) (k : ℕ) :
    ReflTransGen (fun x y => 0 < P x y) i (f^[k] i) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.tail (h _)

variable [Fintype V]

theorem tour_irreducible (hf : Tour f) (h : ∀ i, 0 < P i (f i)) : Irreducible P := by
  intro i j
  obtain ⟨k, rfl⟩ := tour_iff_iterate.mp hf i j
  exact support_iterate h i k

/-- Choosing a first step on a shortest path gives a positive-weight
map with the prescribed root. At the root any positive edge works. -/
theorem select_tree (hp : Law P) {r : V}
    (hr : ∀ i, ReflTransGen (fun x y => 0 < P x y) i r) :
    ∃ f, 0 < wt P f ∧ r ∈ roots f := by
  classical
  let path : ℕ → V → Prop :=
    Nat.rec (fun i => i = r) (fun _ prev i => ∃ j, 0 < P i j ∧ prev j)
  have reaches (i : V) : ∃ n, path n i := by
    induction hr i using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head hij _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, hij, hn⟩
  let inst (i : V) : DecidablePred (fun n => path n i) := fun _ => Classical.propDecidable _
  let d (i : V) := @Nat.find _ (inst i) (reaches i)
  have step (i : V) : ∃ j, 0 < P i j ∧ (i ≠ r → d j < d i) := by
    have hi : path (d i) i := @Nat.find_spec _ (inst i) (reaches i)
    cases he : d i with
    | zero =>
      rw [he] at hi
      have hpos : 0 < ∑ j, P i j := by rw [hp.2]; exact zero_lt_one
      obtain ⟨j, _, hj⟩ := (sum_pos_iff_of_nonneg (fun j _ => hp.1 i j)).mp hpos
      exact ⟨j, hj, fun hn => (hn hi).elim⟩
    | succ n =>
      rw [he] at hi
      obtain ⟨j, hj, hpath⟩ := hi
      exact ⟨j, hj, fun _ => Nat.lt_succ_of_le (@Nat.find_min' _ (inst j) (reaches j) n hpath)⟩
  choose f hf hdec using step
  refine ⟨f, prod_pos (fun i _ => hf i), root_closed_iff.mpr fun T ht hc => ?_⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image T d ht
  by_cases he : i = r
  · exact he ▸ hi
  · exact ((hdec i he).not_ge (hmin _ (hc i hi))).elim

variable [DecidableEq V]

theorem oneMass_pos_iff (hp : Law P) :
    0 < oneMass P ↔ ∃ r, ∀ i, ReflTransGen (fun x y => 0 < P x y) i r := by
  unfold oneMass
  rw [sum_pos_iff_of_nonneg (fun f _ => mul_nonneg (wt_nonneg hp f) (Nat.cast_nonneg _))]
  constructor
  · rintro ⟨f, _, h⟩
    have hwt := pos_of_mul_pos_left h (Nat.cast_nonneg _)
    have hcard := Nat.cast_pos.mp (pos_of_mul_pos_right h (wt_nonneg hp _))
    obtain ⟨r, hr⟩ := card_pos.mp hcard
    have hs (i : V) : 0 < P i (f i) :=
      lt_of_le_of_ne (hp.1 i _) (prod_ne_zero_iff.mp hwt.ne' i (mem_univ _)).symm
    refine ⟨r, fun i => ?_⟩
    obtain ⟨k, hk⟩ := hits_iff_iterate.mp (mem_roots.mp hr) i
    exact mem_singleton.mp hk ▸ support_iterate hs i k
  · rintro ⟨r, hr⟩
    obtain ⟨f, hw, hf⟩ := select_tree hp hr
    exact ⟨f, mem_univ _, mul_pos hw (Nat.cast_pos.mpr (card_pos.mpr ⟨r, hf⟩))⟩

theorem Irreducible.oneMass_pos [Nonempty V] (hi : Irreducible P) (hp : Law P) :
    0 < oneMass P := by
  obtain ⟨r⟩ := ‹Nonempty V›
  exact (oneMass_pos_iff hp).mpr ⟨r, fun i => hi i r⟩

end Kemeny
