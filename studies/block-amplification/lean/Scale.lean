import Amplification

namespace Amplify

open Finset
noncomputable section

/-- A block budget. Empty block labels are allowed. -/
def Large (k L : ℕ) : Prop :=
  ∃ (α B : Type) (_ : Fintype α) (fb : Fintype B)
    (da : DecidableEq α) (db : DecidableEq B)
    (A : Finset (Finset α)) (g : α → B),
    @Fintype.card B fb ≤ k ∧ @UC α da A ∧ @Rare α B da db A g ∧ L ≤ A.card

def cost (f v : ℕ) : ℕ :=
  let r := 4*f
  let w := 8*(r+5)
  8*(1+r*w*v)

theorem cost_pos (f v : ℕ) : 0 < cost f v := by
  unfold cost
  dsimp only
  omega

theorem amplify {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
    (hf : 2 ≤ F.card) (hc : UC F) (hz : Strict F) (n : ℕ) (hn : 1 ≤ n) :
    Large (cost F.card (Fintype.card V) * n) (2 ^ (n*n)) := by
  classical
  obtain ⟨m,h,hl,hu,hm,S,hh,hj,hd,hp,hq⟩ := codes n hn
  let r := 4 * F.card
  let w := 8 * (r+5)
  have hr : 0 < r := by unfold r; omega
  have mh : 0 < m := by omega
  obtain ⟨A,g,u,p,sz⟩ := finite_lift F hf hc hz (r := r) (w := w) rfl rfl S hm
    (by omega) hh hj hd hp hq
  refine ⟨_,_,inferInstance,inferInstance,_,_,A,g,?_,u,p,?_⟩
  · simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod]
    change m + r*m*w*Fintype.card V ≤ 8*(1+r*w*Fintype.card V)*n
    calc
      _ = (1+r*w*Fintype.card V)*m := by ring
      _ ≤ (1+r*w*Fintype.card V)*(8*n) := Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  · apply le_trans _ sz
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos hr mh))
    unfold baseSize
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < F.card)))
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) (by omega))

end
end Amplify
