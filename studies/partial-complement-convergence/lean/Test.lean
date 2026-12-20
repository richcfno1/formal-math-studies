import Orbit

noncomputable section
namespace Dispersion
open Finset


variable {r : Seq}

theorem R.rank_test (h : R r) (i x : ℕ) : r i < star r x ↔ r i ≤ i+x := by
  classical
  have a : Nat.count (miss r) (star r x) = x := Nat.count_nth_of_infinite h.inf x
  have b : i + Nat.count (miss r) (r i) = r i := by
    have u := h.occ_val i
    rw [occ,Nat.count_eq_card_filter_range] at u
    rw [Nat.count_eq_card_filter_range]
    have w := card_filter_add_card_filter_not (s := range (r i)) (fun t => t ∈ Set.range r)
    have g : (range (r i)).filter (miss r) =
        (range (r i)).filter (fun t => t ∉ Set.range r) := by ext z; simp [miss]
    rw [card_range] at w
    rw [g]
    omega
  constructor
  · intro u
    have c : Nat.count (miss r) (r i) ≤ Nat.count (miss r) (star r x) := by
      rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
      exact card_le_card (filter_subset_filter _ (range_mono u.le))
    omega
  intro u
  by_contra! w
  have l := h.separate x i
  have v : Nat.count (miss r) (star r x+1) ≤ Nat.count (miss r) (r i) := by
    rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
    exact card_le_card (filter_subset_filter _ (range_mono (by omega)))
  have z : miss r (star r x) := Nat.nth_mem_of_infinite h.inf x
  rw [Nat.count_succ,ite_eq_left z] at v
  omega

def Step (d e : Seq) : Prop :=
  ∀ i j : ℕ, i < e j ↔ area d (i+1) ≤ j + area e j

theorem R.crossing (h : R r) : Step (gap r) (gap (T r)) := by
  intro i j
  have a := h.occ_star (T r j)
  have t := h.star_gt (h.iter_pos j)
  have b := h.occ_lt (i := i+1) (y := star r (T r j))
  rw [h.rank_test,h.total (i+1),h.transpose.total j] at b
  rw [gap,T]
  rw [h.transpose.total j] at a t ⊢
  omega

theorem Step.unbounded {d e : Seq} (h : Step d e) (i : ℕ) : i < e (area d (i+1)) :=
  (h i _).mpr (Nat.le_add_right _ _)

def evens (r : Seq) (m : ℕ) := (T^[2*m]) r
def odds (r : Seq) (m : ℕ) := T (evens r m)

theorem next (r : Seq) (m : ℕ) : evens r (m+1) = T (odds r m) := by
  rw [evens,Nat.mul_succ,add_comm,Function.iterate_add_apply]
  rfl

theorem R.evens (h : R r) (m : ℕ) : R (Dispersion.evens r m) := by
  induction m with
  | zero => exact h
  | succ m ih => rw [next]; exact ih.transpose.transpose

theorem R.odds (h : R r) (m : ℕ) : R (Dispersion.odds r m) :=
  (h.evens m).transpose

abbrev Track := ℕ → Seq

def Pair (d e : Track) := (∀ m, Step (d m) (e m)) ∧ (∀ m, Step (e m) (d (m+1)))

theorem R.paired (h : R r) : Pair (fun m => gap (Dispersion.evens r m)) (fun m => gap (Dispersion.odds r m)) := by
  exact ⟨fun m => (h.evens m).crossing,fun m => by dsimp; rw [next]; exact (h.odds m).crossing⟩

end Dispersion
