import Multiplicity
import Budget
import Heavy
import LightBound

namespace Amplify

open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {m h : ℕ}

abbrev Row (V : Type) (m r w : ℕ) :=
  (Fin m → Finset (Register (Fin r × Fin m) m)) ×
    ((Fin r × Fin m) × Fin w → Finset V)

def layer (F : Finset (Finset V)) (S : Fin m → Finset (Fin m)) (r w : ℕ)
    (T : Finset (Fin r × Fin m)) : Finset (Row V m r w) :=
  heavy (liftMask S r) m T ×ˢ light F (T.biUnion (switches S r w))

def baseSize (f m h r w : ℕ) := 2 ^ (m*h) * f ^ (r*m*w-h*w)

omit [DecidableEq V] in
theorem layer_one (F : Finset (Finset V)) (S : Fin m → Finset (Fin m)) (r w : ℕ)
    (i : Fin r × Fin m) :
    layer F S r w {i} =
      heavy (liftMask S r) m {i} ×ˢ light F (switches S r w i) := by
  simp [layer]

omit [DecidableEq V] in
theorem layer_count (F : Finset (Finset V)) (S : Fin m → Finset (Fin m)) (r w : ℕ)
    (hh : ∀ a, (S a).card = h) (i : Fin r × Fin m) :
    (layer F S r w {i}).card = baseSize F.card m h r w := by
  rw [layer_one, card_product, heavy_card, singles_one, light_card, switch_card S r w hh]
  simp [liftMask,hh,baseSize]

omit [DecidableEq V] in
theorem layer_disjoint (F : Finset (Finset V)) (S : Fin m → Finset (Fin m)) (r w : ℕ)
    (hh : ∀ a, (S a).card = h) (hp : 0 < h) (i j : Fin r × Fin m) (hne : i ≠ j) :
    Disjoint (layer F S r w {i}) (layer F S r w {j}) := by
  have hv : (liftMask S r i).Nonempty := card_pos.mp (by simpa [liftMask,hh] using hp)
  have dis := heavy_disjoint (liftMask S r) m hne hv
  apply disjoint_left.mpr
  intro x hx hy
  exact disjoint_left.mp dis (mem_product.mp hx).1 (mem_product.mp hy).1

open scoped Classical

theorem pool_closed (F : Finset (Finset V)) (S : Fin m → Finset (Fin m)) (r w : ℕ)
    (hc : ∀ x ∈ F, ∀ y ∈ F, x ∪ y ∈ F)
    (x : Row V m r w) (hx : x ∈ pool (layer F S r w))
    (y : Row V m r w) (hy : y ∈ pool (layer F S r w)) :
    (fun j => x.1 j ∪ y.1 j, fun d => x.2 d ∪ y.2 d) ∈ pool (layer F S r w) := by
  obtain ⟨T,ht,tx⟩ := (pool_mem _ _).mp hx
  obtain ⟨U,_,uy⟩ := (pool_mem _ _).mp hy
  obtain ⟨a,b⟩ := mem_product.mp tx
  obtain ⟨c,d⟩ := mem_product.mp uy
  apply (pool_mem _ _).mpr
  refine ⟨T ∪ U,ht.mono subset_union_left,?_⟩
  rw [layer,union_biUnion]
  exact mem_product.mpr ⟨heavy_join _ _ a c, light_join F hc b d⟩

theorem layer_budget (F : Finset (Finset V)) (S : Fin m → Finset (Fin m)) (r w : ℕ)
    (hf : 2 ≤ F.card) (hw : w = 8 * (r+5)) (hm : m = 2*h+1) (hz : 0 < h)
    (hh : ∀ a, (S a).card = h)
    (hd : ∀ a b, a ≠ b → m ≤ 8 * (S a \ S b).card)
    (hp : ∀ a b, (S a \ S b).card + (S b \ S a).card ≤ h + 3)
    (hq : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      h ≤ (((S a ∩ S b) ∪ (S a ∩ S c)) ∪ (S b ∩ S c)).card + 2) :
    4 * ((parts (Fin r × Fin m)).biUnion (layer F S r w)).card ≤
      baseSize F.card m h r w := by
  apply mixed_small
  intro T ht
  rw [layer,card_product,heavy_card,light_card]
  simp only [Fintype.card_prod,Fintype.card_fin,baseSize]
  have hle := card_le_univ (T.biUnion (switches S r w))
  simp only [Fintype.card_prod,Fintype.card_fin] at hle
  exact loss_budget hf (by omega) hw (singles_bound S r hm hh hp hq ht)
    hle (switch_union S r w hh (by omega) hd ht)

end
end Amplify
