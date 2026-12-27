import Decode

/-! An algebraic simplex with an explicit inverse. -/

noncomputable section
namespace RecordLaw

variable {h : ℝ → ℝ} {B m x : ℝ} {t : ℕ} {L : Law}

def atom (p : List ℝ) : Law := fun g => g p

def simplex (B m : ℝ) (n : ℕ) : Set Law :=
  convexHull ℝ {P | ∃ p, p.length = n ∧ Plan B m p ∧ P = atom p}

def encode (h : ℝ → ℝ) (m x : ℝ) (P : Law) : Law :=
  fun F => P (fun p => ladder h m x p F)

theorem encoded_tree (f : Floor h B) (s : State h B m x) {P}
    (hp : P ∈ simplex B m t) : Attain h B t m x (encode h m x P) := by
  let S := {Q | Attain h B t m x (encode h m x Q)}
  have c : Convex ℝ S := by
    intro A ha C hc a b ha0 hb0 hab
    exact tree_convex (h := h) (x := x) (B := B) (m := m) (t := t)
      (show Attain h B t m x (encode h m x A) from ha)
      (show Attain h B t m x (encode h m x C) from hc) ha0 hb0 hab
  refine convexHull_min ?_ c hp
  rintro _ ⟨p, rfl, vp, rfl⟩
  exact ladder_tree f s vp

theorem decoded_plan (f : Floor h B) (s : State h B m x) (hx : h m < x)
    (a : Attain h B t m x L) :
    decode h m x L ∈ simplex B m t ∧ encode h m x (decode h m x L) = L := by
  let S := {K | decode h m x K ∈ simplex B m t ∧ encode h m x (decode h m x K) = K}
  have c : Convex ℝ S := by
    rintro A ⟨ha, ea⟩ C ⟨hc, ec⟩ a b ha0 hb0 hab
    constructor
    · exact convex_convexHull ℝ _ ha hc ha0 hb0 hab
    · change a • encode h m x (decode h m x A) + b • encode h m x (decode h m x C) = _
      rw [ea, ec]
  refine convexHull_min ?_ c (reduce_tree f a)
  rintro _ ⟨p, rfl, vp, rfl⟩
  have e : decode h m x (ladder h m x p) = atom p := funext (inverse_ladder f s hx vp)
  unfold S
  simp only [Set.mem_ofPred_eq, e]
  exact ⟨subset_convexHull ℝ _ ⟨p, rfl, vp, rfl⟩, rfl⟩

theorem decoded_encoded (f : Floor h B) (s : State h B m x) (hx : h m < x)
    {P} (hp : P ∈ simplex B m t) : decode h m x (encode h m x P) = P := by
  let S := {Q | decode h m x (encode h m x Q) = Q}
  have c : Convex ℝ S := by
    intro A ha C hc a b _ _ _
    change a • decode h m x (encode h m x A) + b • decode h m x (encode h m x C) = _
    exact congrArg₂ (· + ·) (congrArg (a • ·) ha) (congrArg (b • ·) hc)
  refine convexHull_min ?_ c hp
  rintro _ ⟨p, rfl, vp, rfl⟩
  exact funext (inverse_ladder f s hx vp)

theorem unique_mixture (f : Floor h B) (s : State h B m x) (hx : h m < x) :
    Attain h B t m x L ↔ ∃! P, P ∈ simplex B m t ∧ encode h m x P = L := by
  constructor
  · intro a
    refine ⟨decode h m x L, decoded_plan f s hx a, ?_⟩
    rintro P ⟨hp, rfl⟩
    exact (decoded_encoded f s hx hp).symm
  · rintro ⟨P, ⟨hp, rfl⟩, _⟩
    exact encoded_tree f s hp

/-- Certify a raw functional, including detection of any part lost by decoding. -/
theorem membership (f : Floor h B) (s : State h B m x) (hx : h m < x) :
    Attain h B t m x L ↔
      decode h m x L ∈ simplex B m t ∧ encode h m x (decode h m x L) = L := by
  refine ⟨decoded_plan f s hx, fun e => ?_⟩
  exact e.2 ▸ encoded_tree f s e.1

end RecordLaw
