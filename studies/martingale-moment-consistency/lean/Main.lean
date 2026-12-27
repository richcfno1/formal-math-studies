import Identify
import Pairs

noncomputable section
open Finset
namespace MomentPath

variable {p q : Law} {xs : History}

theorem rigidity (hp : Dist p) (hq : Dist q)
    (a : Dominates p q) (b : Dominates q p) (f : ℝ → ℝ) :
    p (fun x => f |x|) = q (fun x => f |x|) := by
  obtain ⟨S,r,u,_,n⟩ := radii_both hp hq
  have d := positive_identified r u (fun t ht => le_antisymm (a t ht) (b t ht))
  have e : p (fun x => f |x| - f 0) = q (fun x => f |x| - f 0) := by
    rw [magnitude_sum r (fun x => f x - f 0), magnitude_sum u (fun x => f x - f 0)]
    refine sum_congr rfl fun x hx => ?_
    rcases (n x hx).eq_or_lt with g|g
    · simp [← g]
    rw [d x hx g]
  rw [minus p (fun x => f |x|) (fun _ => f 0), minus q (fun x => f |x|) (fun _ => f 0),
    hp.const, hq.const] at e
  linarith

theorem universal (hp : Dist p) (h : Reach p xs q) :
    (∀ r, Reach p xs r → Dominates q r) ↔
      ∀ f : ℝ → ℝ, q (fun x => f |x|) = output p xs (fun x => f |x|) := by
  have g := greedy hp hp (fun _ _ => le_rfl) rfl h
  have d := sound hp g.1
  constructor
  · intro a
    exact rigidity (reach_dist hp h).1 (reach_dist hp d).1 (a _ d) g.2.1
  intro e r hr t ht
  have z : q (hinge t) = output p xs (hinge t) := e (fun x => max (x - t) 0 ^ 2)
  exact z.trans_le ((greedy hp hp (fun _ _ => le_rfl) rfl hr).2.1 t ht)

theorem next_interval (hp : Dist p) (h : Accept p xs) {b B t : ℝ}
    (ht : 0 ≤ t) (e : output p xs (raised t) = b) :
    (∃ q, Reach p (xs ++ [(b,B)]) q) ↔ floorMoment (output p xs) t ≤ B ∧ B ≤ b := by
  rw [consistency hp, accept_append, Accept, Accept, and_true, and_iff_right h]
  exact sharp_interval (reach_dist hp (sound hp h)).1 ht e

theorem centered (xs : History) :
    Accept origin xs ↔ ∃ q T, Reach origin xs q ∧ Covers q T ∧
    T.card ≤ 1 + 2*xs.length ∧ ∀ r, Reach origin xs r → Dominates q r := by
  constructor
  · intro h
    have v : Covers origin {0} := fun _ _ e => e _ (mem_singleton_self _)
    simpa using witness origin_dist v (mem_singleton_self 0) h
  rintro ⟨q,_,g,_⟩
  exact (consistency origin_dist).mp ⟨q,g⟩

theorem pair_obstruction :
    (∃ q, Reach origin [(1/4,1/4),(1/2,3/8)] q) ∧
    (∃ q, Reach origin [(1/4,1/4),(9/16,99/256)] q) ∧
    (∃ q, Reach origin [(1/2,3/8),(9/16,99/256)] q) ∧
    ¬ ∃ q, Reach origin [(1/4,1/4),(1/2,3/8),(9/16,99/256)] q := by
  simp only [consistency origin_dist, Accept, and_true]
  exact ⟨⟨first_step.1,joint_step.1⟩, ⟨first_step.1,first_third⟩,
    ⟨second_step.1,second_third⟩, fun h => fails h.2.2⟩

end MomentPath
