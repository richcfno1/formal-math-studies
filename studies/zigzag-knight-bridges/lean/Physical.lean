import Bijection
import Masks

open Finset
namespace Zigzag
noncomputable section

/-- Families of actual arrays of moves. Every entry is used. -/
def walks (n i : ℕ) : Finset (Fin i → Move) :=
  (paths n i).image fun p k => decode p k.val

theorem walks_mem (n i : ℕ) (d : ℕ → Move) :
    (fun k : Fin i => d k.val) ∈ walks n i ↔ Walk n i d := by
  rw [walks,mem_image]
  constructor
  · rintro ⟨p,hp,h⟩
    have he (k : ℕ) (hk : k < i) : decode p k = d k := congrFun h ⟨k,hk⟩
    refine (path_iff _ _ _).mpr ⟨p,⟨hp,he⟩,?_⟩
    exact fun q hq => (recode hq.1 hq.2).trans (recode hp he).symm
  · intro h
    exact ⟨_,encode_mem h,funext fun k => decode_encode h _ k.isLt⟩

theorem walk_width {n i : ℕ} {d : ℕ → Move} (h : Walk n i d) : i ≤ n := by
  by_contra hh
  have hm := encode_mem h
  have hw : W n i ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ⟨_,hm⟩) : (0:ℝ) < _).ne'
  exact hh (support hw).1

theorem count_walks (n i : ℕ) : ((walks n i).card : ℝ) = W n i := by
  unfold walks W
  rw [card_image_of_injOn]
  intro p hp q hq h
  have he (k : ℕ) (hk : k < i) : decode p k = decode q k := congrFun h ⟨k,hk⟩
  exact (recode hp he).trans (recode hq (fun _ _ => rfl)).symm

def pathMean (n : ℕ) : ℝ :=
  (∑ i ∈ range (n+1), (walks n i).card * (i : ℝ)) /
    (∑ i ∈ range (n+1), ((walks n i).card : ℝ))

theorem pathMean_eq (n : ℕ) : pathMean n = expectedSteps n := by
  simp only [pathMean,count_walks,expectedSteps,avg,mass]

end
end Zigzag
