import Spectrum
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Recenter an affine constraint at a point of the requested subgroup. -/
def inside (K : Plane k V) (b : Band k V) : Band k V :=
  ⟨if h : ∃ x ∈ K, x - b.pole ∈ b.room then h.choose else 0, K ⊓ b.room, b.punctured⟩

def meets (K : Plane k V) (bs : List (Band k V)) : Prop :=
  ∀ b ∈ bs, b.pole ∈ K ⊔ b.room

theorem inside_pole (K : Plane k V) (b : Band k V) (hb : b.pole ∈ K ⊔ b.room) :
    (inside K b).pole ∈ K ∧ (inside K b).pole - b.pole ∈ b.room := by
  have he : ∃ x ∈ K, x - b.pole ∈ b.room := by
    obtain ⟨x, hx, y, hy, e⟩ := mem_sup.mp hb
    exact ⟨x, hx, by rw [← e]; simpa using b.room.neg_mem hy⟩
  simp only [inside, dite_eq_left he]
  exact he.choose_spec

theorem inside_iff (K : Plane k V) (b : Band k V) (hb : b.pole ∈ K ⊔ b.room)
    (x : V) :
    x - (inside K b).pole ∈ (inside K b).room ↔ x ∈ K ∧ x - b.pole ∈ b.room := by
  obtain ⟨h₁, h₂⟩ := inside_pole K b hb
  change x - (inside K b).pole ∈ K ⊓ b.room ↔ _
  rw [mem_inf]
  constructor
  · rintro ⟨hx, hu⟩
    exact ⟨by simpa using K.add_mem hx h₁, by simpa using b.room.add_mem hu h₂⟩
  · rintro ⟨hx, hu⟩
    exact ⟨K.sub_mem hx h₁, by simpa using b.room.sub_mem hu h₂⟩

theorem inside_words (K : Plane k V) (bs : List (Band k V)) (xs : List V) (hb : meets K bs) :
    compatible (bs.map (inside K)) xs ↔ compatible bs xs ∧ ∀ x ∈ xs, x ∈ K := by
  unfold compatible
  induction bs generalizing xs with
  | nil => cases xs <;> simp
  | cons b bs ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.map_cons, List.forall₂_cons, List.forall_mem_cons]
      rw [inside_iff K b (hb b (by simp)), ih _ (fun c hc => hb c (by simp [hc]))]
      tauto

theorem inside_nested (K : Plane k V) {bs : List (Band k V)} (hn : nested bs) :
    nested (bs.map (inside K)) :=
  List.pairwise_map.mpr (hn.imp (fun h => inf_le_inf_left _ h))

theorem meets_of_word {K : Plane k V} {bs : List (Band k V)} {xs : List V}
    (hx : compatible bs xs) (hk : ∀ x ∈ xs, x ∈ K) : meets K bs := by
  induction hx with
  | nil => simp [meets]
  | @cons b x bs xs h _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hm
    · exact mem_sup.mpr ⟨x, hk x (by simp), _, c.room.neg_mem h, by abel⟩
    · exact ih (fun y hy => hk y (by simp [hy])) c hm

theorem target_criterion [Fintype V] (H K : Plane k V) (bs : List (Band k V))
    (hn : nested bs) :
    (∃ xs, compatible bs xs ∧ aggregate H xs = K) ↔
      H ≤ K ∧ meets K bs ∧ ht K ≤ ht H + bs.length ∧
        cuts (ht K) H (bs.map (inside K)) := by
  have ha : agrees H H (bs.map (inside K)) := fun _ _ => rfl
  have hi := inside_nested K hn
  rw [← List.length_map (f := inside K) (as := bs), ← upper_cuts]
  constructor
  · rintro ⟨xs, hx, he⟩
    obtain ⟨h, hm⟩ := (aggregate_le _ _ _).mp he.le
    have hb := meets_of_word hx hm
    exact ⟨h, hb, (spectrum_bounds H H _ hi ha (r := ht K)
      ⟨xs, (inside_words K bs xs hb).mpr ⟨hx, hm⟩, congrArg ht he⟩).2⟩
  · rintro ⟨h, hb, hr⟩
    obtain ⟨xs, hx, he⟩ := upper_realized H H _ hi ha
    obtain ⟨hc, hm⟩ := (inside_words K bs xs hb).mp hx
    exact ⟨xs, hc, Submodule.eq_of_le_of_finrank_le
      ((aggregate_le _ _ _).mpr ⟨h, hm⟩) (hr.trans_eq he.symm)⟩

end Ramification
