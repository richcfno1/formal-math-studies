import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

namespace Amplify

open Finset

noncomputable section

def UC {α : Type} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ∪ y ∈ F

def Rare {α B : Type} [DecidableEq α] [DecidableEq B]
    (F : Finset (Finset α)) (g : α → B) : Prop :=
  ∀ b, 2 * (F.filter fun x => b ∈ x.image g).card < F.card

variable {J R D V : Type} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]

/-- Encode each pair of rows as a set of tagged positions. -/
def encodeRow (x : (J → Finset R) × (D → Finset V)) :
    Finset ((J × R) ⊕ (D × V)) :=
  univ.filter fun p =>
    (match p with
    | .inl (j, r) => decide (r ∈ x.1 j)
    | .inr (d, v) => decide (v ∈ x.2 d) : Bool) = true

omit [DecidableEq J] [DecidableEq D] in
theorem encode_left (x : (J → Finset R) × (D → Finset V)) (j : J) (r : R) :
    Sum.inl (j, r) ∈ encodeRow x ↔ r ∈ x.1 j := by
  simp [encodeRow]

omit [DecidableEq J] [DecidableEq D] in
theorem encode_right (x : (J → Finset R) × (D → Finset V)) (d : D) (v : V) :
    Sum.inr (d, v) ∈ encodeRow x ↔ v ∈ x.2 d := by
  simp [encodeRow]

omit [DecidableEq J] [DecidableEq D] in
theorem encode_injective :
    Function.Injective (encodeRow (J := J) (R := R) (D := D) (V := V)) := by
  intro x y he
  apply Prod.ext
  · funext j
    ext r
    rw [← encode_left, ← encode_left y, he]
  · funext d
    ext v
    rw [← encode_right, ← encode_right y, he]

theorem encode_union (x y : (J → Finset R) × (D → Finset V)) :
    encodeRow (fun j => x.1 j ∪ y.1 j, fun d => x.2 d ∪ y.2 d) =
      encodeRow x ∪ encodeRow y := by
  ext p
  rcases p with ⟨j, r⟩ | ⟨d, v⟩
  · simp only [encode_left, mem_union]
  · simp only [encode_right, mem_union]

/-- A left block records any hit in its register. -/
theorem encode_block (x : (J → Finset R) × (D → Finset V)) (j : J) :
    Sum.inl j ∈ (encodeRow x).image (Sum.map Prod.fst id) ↔ (x.1 j).Nonempty := by
  constructor
  · intro hj
    obtain ⟨p, hp, he⟩ := mem_image.mp hj
    rcases p with ⟨k, r⟩ | ⟨d, v⟩
    · have hk : k = j := Sum.inl.inj he
      subst k
      exact ⟨r, (encode_left x j r).mp hp⟩
    · cases he
  · rintro ⟨r, hr⟩
    exact mem_image.mpr ⟨Sum.inl (j, r), (encode_left x j r).mpr hr, rfl⟩

/-- On the right, each position has a separate block. -/
theorem encode_bit (x : (J → Finset R) × (D → Finset V)) (d : D) (v : V) :
    Sum.inr (d, v) ∈ (encodeRow x).image (Sum.map Prod.fst id) ↔ v ∈ x.2 d := by
  constructor
  · intro hv
    obtain ⟨p, hp, he⟩ := mem_image.mp hv
    rcases p with ⟨j, r⟩ | q
    · cases he
    · have hq : q = (d, v) := Sum.inr.inj he
      subst q
      exact (encode_right x d v).mp hp
  · intro hv
    exact mem_image.mpr ⟨Sum.inr (d, v), (encode_right x d v).mpr hv, rfl⟩

theorem encode (G : Finset ((J → Finset R) × (D → Finset V)))
    (hc : ∀ x ∈ G, ∀ y ∈ G, (fun j => x.1 j ∪ y.1 j, fun d => x.2 d ∪ y.2 d) ∈ G)
    (hh : ∀ j, 2 * (G.filter fun x => (x.1 j).Nonempty).card < G.card)
    (hl : ∀ d v, 2 * (G.filter fun x => v ∈ x.2 d).card < G.card) :
    ∃ (A : Finset (Finset ((J × R) ⊕ (D × V))))
      (g : ((J × R) ⊕ (D × V)) → (J ⊕ (D × V))),
      UC A ∧ Rare A g ∧ A.card = G.card := by
  refine ⟨G.image encodeRow, Sum.map Prod.fst id, ?_, ?_,
    card_image_of_injective G encode_injective⟩
  · intro s hs t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨_, hc x hx y hy, encode_union x y⟩
  · intro b
    rw [filter_image, card_image_of_injective _ encode_injective,
      card_image_of_injective _ encode_injective]
    rcases b with j | ⟨d, v⟩
    · rw [filter_congr (fun x _ => encode_block x j)]
      exact hh j
    · rw [filter_congr (fun x _ => encode_bit x d v)]
      exact hl d v

end
end Amplify
