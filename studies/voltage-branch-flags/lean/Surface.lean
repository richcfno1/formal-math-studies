import Connectivity
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def surface (a b : List (Entry k V)) : List (Piece k V) :=
  [⟨a, none⟩, ⟨b, some 0⟩]

theorem surface_order (a b : List (Entry k V)) :
    slots (surface a b) = a ++ b := by simp [slots, surface]

theorem surface_seeded (a b : List (Entry k V)) :
    seeded ⊥ (surface a b) := by
  simp [seeded, surface]

theorem actual_branches [Fintype V] (H : Plane k V) (b : List (Entry k V))
    (hb : ∀ u ∈ b, u.band.punctured = true) {xs : List V} (hx : xs ∈ lists H b) :
    ∀ x ∈ xs, x ≠ 0 := by
  induction b generalizing H xs with
  | nil =>
    have : xs = [] := by simpa [lists, registry, words] using hx
    simp [this]
  | cons u b ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨hy, _, hys⟩ := (lists_step _ _ _ _ _).mp hx
      exact List.forall_mem_cons.mpr ⟨hy.2 (hb _ (by simp)), ih _ (fun _ h => hb _ (by simp [h])) hys⟩

variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Fintype V]

/-- The orientable bouquet presentation with ordinary handles and puncture loops. -/
def presentation (g : ℕ) (xs ys : List V) : Prop :=
  xs.length = 2 * g ∧ (∀ u v, Walk (xs ++ ys) u v) ∧ ys.sum = 0 ∧ ∀ y ∈ ys, y ≠ 0

theorem surface_mem (g : ℕ) (a b : List (Entry (ZMod p) V))
    (ha : a.length = 2 * g) (hb : ∀ u ∈ b, u.band.punctured = true) (xs ys : List V) :
    [xs, ys] ∈ transitiveWords p (surface a b) ↔
    xs ∈ lists ⊥ a ∧ ys ∈ lists (sheets p xs) b ∧ presentation g xs ys := by
  rw [transitiveWords, Finset.mem_filter, surface, joint_iff, joint_iff]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  constructor
  · rintro ⟨⟨hx, _, hy, he, _⟩, hw⟩
    exact ⟨hx, hy, (lists_len _ _ hx).trans ha, hw, he _ rfl, actual_branches _ _ hb hy⟩
  · rintro ⟨hx, hy, _, hw, he, _⟩
    exact ⟨⟨hx, by simp, hy, by simpa using he, by simp [jointWords]⟩, hw⟩

theorem surface_shape (a b : List (Entry (ZMod p) V)) {ws : List (List V)}
    (h : ws ∈ transitiveWords p (surface a b)) :
    ∃ xs ys, ws = [xs, ys] := by
  have h' := (Finset.mem_filter.mp h).1
  cases ws with
  | nil => simp [surface, jointWords, prepend] at h'
  | cons xs ws =>
    have hw := ((joint_iff _ _ _ _ _).mp h').2.2
    cases ws with
    | nil => simp [jointWords, prepend] at hw
    | cons ys ws =>
      have he := ((joint_iff _ _ _ _ _).mp hw).2.2
      simp [jointWords] at he
      exact ⟨xs, ys, by rw [he]⟩

theorem surface_formula (a b : List (Entry (ZMod p) V)) (ho : ordered (a ++ b)) :
    (transitiveWords p (surface a b)).card =
      if finish (finish 0 a) b = finrank (ZMod p) V then
        score ⊥ (fun _ => 0) (registry a) *
          charged (aggregate ⊥ (poles a)) (finish 0 a) 0 b
      else 0 := by
  rw [transitive_count p _ (by rw [surface_order]; exact ho) (surface_seeded a b),
    surface_order, finish_append]
  simp [productCount, surface, pieceCount]

end Ramification
