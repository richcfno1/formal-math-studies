import Bands
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

variable {I α : Type*} [Preorder I]

def fits (E : I → Finset α) (d r : I → ℕ) (w : List I) (x : α) : Prop :=
  ∀ i ∈ w, r i = if x ∈ E i then d i else d i + 1

/-- We have already excluded a set of size c nested below every remaining event. -/
def tally (N : ℕ) (M d r : I → ℕ) : List I → ℕ → ℕ
  | [], c => N - c
  | i :: w, c =>
      if r i = d i then
        if ∀ j ∈ w, r j = d j then M i - c else 0
      else if r i = d i + 1 then tally N M d r w (M i) else 0

theorem tally_aux (s : Finset α) (E : I → Finset α) (M d r : I → ℕ)
    (hE : Monotone E) (hEs : ∀ i, E i ⊆ s)
    (w : List I) (hM : ∀ i ∈ w, (E i).card = M i)
    (hw : w.Pairwise (· ≤ ·))
    (c : Finset α) (hc : c ⊆ s) (hce : ∀ i ∈ w, c ⊆ E i) :
    ((s \ c).filter (fits E d r w)).card = tally s.card M d r w c.card := by
  induction w generalizing c with
  | nil => rw [Finset.filter_true_of_mem (fun x _ => by simp [fits]), tally,
      Finset.card_sdiff_of_subset hc]
  | cons i w ih =>
    obtain ⟨hw₀, hw₁⟩ := List.pairwise_cons.mp hw
    have hem := hM i (by simp)
    have hei := hce i (by simp)
    have hf (x : α) :
        fits E d r (i :: w) x ↔
          (r i = if x ∈ E i then d i else d i + 1) ∧ fits E d r w x := by
      simp [fits]
    rw [tally]
    split
    next heq =>
      split
      next hrest =>
        have h : (s \ c).filter (fits E d r (i :: w)) = E i \ c := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_sdiff, hf]
          constructor
          · rintro ⟨⟨_, hx⟩, hi, _⟩
            exact ⟨by by_contra hn; rw [ite_eq_right hn] at hi; omega, hx⟩
          · rintro ⟨hi, hx⟩
            refine ⟨⟨hEs i hi, hx⟩, by rw [ite_eq_left hi]; exact heq, ?_⟩
            intro j hj
            rw [ite_eq_left (hE (hw₀ j hj) hi), hrest j hj]
        rw [h, Finset.card_sdiff_of_subset hei, hem]
      next hrest =>
        apply Finset.card_eq_zero.mpr
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro x hx
        obtain ⟨hi, hr⟩ := (hf x).mp (Finset.mem_filter.mp hx).2
        have he : x ∈ E i := by by_contra hn; rw [ite_eq_right hn] at hi; omega
        apply hrest
        intro j hj
        simpa only [ite_eq_left (hE (hw₀ j hj) he)] using hr j hj
    next hne =>
      split
      next hsucc =>
        have h : (s \ c).filter (fits E d r (i :: w)) = (s \ E i).filter (fits E d r w) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_sdiff, hf]
          constructor
          · rintro ⟨⟨hx, _⟩, hi, hr⟩
            exact ⟨⟨hx, fun he => hne (by simpa [he] using hi)⟩, hr⟩
          · rintro ⟨⟨hx, he⟩, hr⟩
            exact ⟨⟨hx, mt (@hei x) he⟩, by rw [ite_eq_right he]; exact hsucc, hr⟩
        rw [h, ← hem]
        exact ih (fun j hj => hM j (by simp [hj])) hw₁ _ (hEs i) (fun j hj => hE (hw₀ j hj))
      next hfail =>
        apply Finset.card_eq_zero.mpr
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro x hx
        have hi := ((hf x).mp (Finset.mem_filter.mp hx).2).1
        split at hi <;> contradiction

theorem tally_count (s : Finset α) (E : I → Finset α) (M d r : I → ℕ)
    (hE : Monotone E) (hEs : ∀ i, E i ⊆ s)
    (w : List I) (hM : ∀ i ∈ w, (E i).card = M i)
    (hw : w.Pairwise (· ≤ ·)) :
    (s.filter (fits E d r w)).card = tally s.card M d r w 0 := by
  simpa using tally_aux s E M d r hE hEs w hM hw ∅ (Finset.empty_subset _)
    (fun _ _ => Finset.empty_subset _)

end Ramification
