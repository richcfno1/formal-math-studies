import Products
import Encode
import Code

namespace Amplify

open Finset
noncomputable section

open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n m h r w : ℕ}

def Strict (F : Finset (Finset V)) : Prop :=
  ∀ v, 2 * (F.filter fun x => v ∈ x).card < F.card

theorem finite_lift (F : Finset (Finset V)) (hf : 2 ≤ F.card) (hc : UC F)
    (hz : Strict F) (hr : r = 4*F.card) (hw : w = 8*(r+5))
    (S : Fin m → Finset (Fin m)) (hm : m = 2*h+1) (hp : 0 < h)
    (hh : ∀ a, (S a).card = h)
    (hj : ∀ j, (univ.filter fun a => j ∈ S a).card = h)
    (hd : ∀ a b, a ≠ b → m ≤ 8 * (S a \ S b).card)
    (hu : ∀ a b, (S a \ S b).card + (S b \ S a).card ≤ h + 3)
    (hq : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      h ≤ (((S a ∩ S b) ∪ (S a ∩ S c)) ∪ (S b ∩ S c)).card + 2) :
    ∃ (A : Finset (Finset ((Fin m × Register (Fin r × Fin m) m) ⊕
        (((Fin r × Fin m) × Fin w) × V))))
      (g : ((Fin m × Register (Fin r × Fin m) m) ⊕ (((Fin r × Fin m) × Fin w) × V)) →
        (Fin m ⊕ (((Fin r × Fin m) × Fin w) × V))),
      UC A ∧ Rare A g ∧ r*m*baseSize F.card m h r w ≤ A.card := by
  let G := layer F S r w
  let N := baseSize F.card m h r w
  have hs : ∀ i, (G {i}).card = N := layer_count F S r w hh
  have hl := pool_lower G hs (layer_disjoint F S r w hh hp)
  have hn : 0 < N := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2))
    (Nat.pow_pos (by omega : 0 < F.card))
  have hb := layer_budget F S r w hf hw hm hp hh hd hu hq
  have freq (j : Fin m) :
      2 * ((pool G).filter fun x => (x.1 j).Nonempty).card < (pool G).card := by
    apply pool_rare G hn hl hb
    apply frequent_mask_bound _ _ (fun i => j ∈ liftMask S r i) hs
    · intro i x hx
      exact (heavy_hit _ _ (mem_product.mp hx).1 j).mp
    · rw [mask_count S r hj, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      nlinarith
  have freq' (d : (Fin r × Fin m) × Fin w) (v : V) :
      2 * ((pool G).filter fun x => v ∈ x.2 d).card < (pool G).card := by
    apply pool_rare G hn hl hb
    simp only [G, layer_one] at hs ⊢
    exact light_bound F S (fun i => heavy (liftMask S r) m {i}) hr hf
      (by omega) hz hs d v
  obtain ⟨A,g,u,p,he⟩ := encode (pool G) (pool_closed F S r w hc) freq freq'
  refine ⟨A,g,?_,?_,?_⟩
  · convert u using 1
  · convert p using 1
  simpa only [he, Fintype.card_prod,Fintype.card_fin,N] using hl

end
end Amplify
