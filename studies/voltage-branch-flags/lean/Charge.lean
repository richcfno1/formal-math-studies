import Capping
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem ordered_snoc (us : List (Entry k V)) (u : Entry k V)
    (ho : ordered (us ++ [u])) :
    ordered us ∧ ∀ v ∈ us, v.band.room ≤ u.band.room := by
  obtain ⟨h, _, he⟩ := List.pairwise_append.mp ho
  exact ⟨h, fun v hv => he v hv u (by simp)⟩

variable [Fintype k]

/-- The innermost recursive call takes the reversed list of remaining branch slots. -/
def chargedAux (B : Plane k V) (r : ℕ) (z : V) : List (Entry k V) → ℕ
  | [] => if 0 = z then 1 else 0
  | u :: us =>
      if gate r us.reverse u z then
        score B (fun _ => r) (registry us.reverse) -
          (if u.band.punctured then chargedAux B r z us else 0)
      else 0

def charged (B : Plane k V) (r : ℕ) (z : V) (us : List (Entry k V)) : ℕ :=
  chargedAux B r z us.reverse

theorem charged_snoc (B : Plane k V) (r : ℕ) (z : V)
    (us : List (Entry k V)) (u : Entry k V) :
    charged B r z (us ++ [u]) =
      if gate r us u z then
        score B (fun _ => r) (registry us) -
          (if u.band.punctured then charged B r z us else 0)
      else 0 := by
  rw [charged, List.reverse_append, List.reverse_singleton, List.singleton_append,
    chargedAux, List.reverse_reverse, charged]

theorem charged_count [Fintype V] (H B : Plane k V) (z : V) (us : List (Entry k V))
    (ho : ordered us) (ha : alignedWith H B us) (hz : z ∈ H) :
    (balanced H us z).card = charged B (ht H) z us := by
  induction us using List.reverseRecOn with
  | nil =>
    simp [balanced, lists, registry, words, charged, chargedAux, Finset.filter_singleton]
    by_cases h : 0 = z <;> simp [h]
  | append_singleton us u ih =>
    obtain ⟨h, hu⟩ := ordered_snoc us u ho
    have a : alignedWith H B us := fun v hv => ha v (by simp [hv])
    rw [closing_card _ _ _ _ hz hu, lists_count H B us h a, ih h a, charged_snoc]

omit [Fintype k] in
theorem empty_cap [Fintype V] (H : Plane k V) (z : V) (us : List (Entry k V))
    (u : Entry k V) (hz : z ∈ H) (ho : ordered (us ++ [u]))
    (hr : finish (ht H) us ≠ u.height) :
    balanced H (us ++ [u]) z = ∅ := by
  rw [closing_image H us u z hz (ordered_snoc us u ho).2, ite_eq_right (fun h => hr h.1)]

end Ramification
