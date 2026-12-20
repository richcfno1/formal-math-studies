import Single

namespace Tagiuri
noncomputable section
open Finset
variable {q r i j : ℕ} {p t : List (ℤ × ℤ)} {x : ℤ}

def keep (q : ℕ) := 2*((tri q-1)/2)+1
def pairs (q : ℕ) := (board q).take (keep q)
def chain (q : ℕ) := (pairs q).map (cut q)

theorem nested (q : ℕ) : (pairs q).IsPrefix (pairs (q+1)) := by
  have h : (board q).length ≤ keep (q+1) := by
    have a : tri (q+1)=tri q+(q+1) := by nlinarith [twice q,twice (q+1)]
    rw [board_size]
    unfold keep
    omega
  have b := (List.prefix_append (board q) (layer (q+1))).take (keep (q+1))
  rw [List.take_of_length_le h] at b
  exact (List.take_prefix _ _).trans b

theorem legitimate (hq : 1 ≤ q) :
    allowed q (chain q) ∧ ((chain q).map Prod.fst).Nodup ∧
    (∀ c ∈ chain q, c.1.length=1) := by
  have e : (pairs q).IsPrefix (board q) := List.take_prefix _ _
  refine ⟨⟨⟨(tri q-1)/2,?_⟩,?_⟩,?_,?_⟩
  · rw [chain,List.length_map,pairs,List.length_take,board_size]
    have z : 1 ≤ tri q := by nlinarith [twice q]
    unfold keep
    omega
  · intro c h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact cut_ok (good_board q x (e.subset hx))
  · rw [chain,List.map_map]
    exact (e.nodup (board_nodup q)).map (by intro a c h; simpa [cut] using h)
  · intro c h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    rfl

theorem linear (b : ℕ) : 4*b+2 ≤ (allWeights (chain (4*b+2))).card := by
  let q := 4*b+2
  have a : tri q = 2*(4*b^2+5*b+1)+1 := by unfold q; nlinarith [twice (4*b+2)]
  have e : keep q = (board q).length := by
    rw [board_size]
    unfold keep
    omega
  have f : chain q = fan q := by rw [chain,pairs,e,List.take_length,fan]
  change q ≤ (allWeights (chain q)).card
  rw [f]
  exact fan_rich (by unfold q; omega)

theorem no_bound : ¬ ∃ b, ∀ q, 1 ≤ q → (allWeights (chain q)).card ≤ b := by
  rintro ⟨b,h⟩
  have a := h (4*b+2) (by omega)
  have c := linear b
  omega

end
end Tagiuri
