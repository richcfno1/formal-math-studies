import HeavyDefs
import Mathlib.Tactic.Linarith

namespace Amplify

open Finset
noncomputable section

variable {I : Type} [DecidableEq I] {m h : ℕ}

omit [DecidableEq I] in
theorem singles_one (B : I → Finset (Fin m)) (i : I) :
    singles B {i} = B i := by
  ext j
  by_cases p : j ∈ B i <;> simp [singles, filter_singleton, p]

theorem pair_bound (B : I → Finset (Fin m)) {i k : I} (hne : i ≠ k) :
    (singles B {i,k}).card ≤ (B i \ B k).card + (B k \ B i).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro j hj
  by_cases p : j ∈ B i <;> by_cases q : j ∈ B k <;>
    simp [singles, filter_insert, filter_singleton, p, q, hne] at hj ⊢

omit [DecidableEq I] in
theorem overlap (B : I → Finset (Fin m)) {T : Finset I} {a b : I}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    Disjoint (singles B T) (B a ∩ B b) := by
  apply disjoint_left.mpr
  intro j hj hj'
  obtain ⟨u,hu⟩ := card_eq_one.mp (mem_filter.mp hj).2
  have x : a ∈ ({u} : Finset I) := hu ▸ mem_filter.mpr ⟨ha,(mem_inter.mp hj').1⟩
  have y : b ∈ ({u} : Finset I) := hu ▸ mem_filter.mpr ⟨hb,(mem_inter.mp hj').2⟩
  exact hab ((mem_singleton.mp x).trans (mem_singleton.mp y).symm)

def liftMask (S : Fin m → Finset (Fin m)) (r : ℕ) (i : Fin r × Fin m) := S i.2

theorem mask_count (S : Fin m → Finset (Fin m)) (r : ℕ)
    (hc : ∀ j, (univ.filter fun a => j ∈ S a).card = h) (j : Fin m) :
    (univ.filter fun i => j ∈ liftMask S r i).card = r*h := by
  unfold liftMask
  rw [← univ_product_univ, filter_product_right (fun x => j ∈ S x),
    card_product, hc, card_univ, Fintype.card_fin]

theorem singles_bound (S : Fin m → Finset (Fin m)) (r : ℕ)
    (hm : m = 2*h+1) (hh : ∀ a, (S a).card = h)
    (hp : ∀ a b, (S a \ S b).card + (S b \ S a).card ≤ h + 3)
    (hq : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      h ≤ (((S a ∩ S b) ∪ (S a ∩ S c)) ∪ (S b ∩ S c)).card + 2)
    {T : Finset (Fin r × Fin m)} (ht : 2 ≤ T.card) :
    (singles (liftMask S r) T).card ≤ h + 3 := by
  rcases ht.eq_or_lt with e | lt
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp e.symm
    exact (pair_bound _ hab).trans (hp a.2 b.2)
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp lt
  let B := liftMask S r
  let U := ((B a ∩ B b) ∪ (B a ∩ B c)) ∪ (B b ∩ B c)
  have ds : Disjoint (singles B T) U :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨overlap B ha hb ab, overlap B ha hc ac⟩, overlap B hb hc bc⟩
  have bound := card_le_univ (singles B T ∪ U)
  rw [card_union_of_disjoint ds, Fintype.card_fin] at bound
  have hu : h ≤ U.card + 2 := by
    by_cases x : a.2 = b.2
    · have s : S a.2 ⊆ U := by
        intro j hj
        simp [U,B,liftMask,← x,hj]
      have := card_le_card s
      rw [hh] at this
      omega
    by_cases y : a.2 = c.2
    · have s : S a.2 ⊆ U := by
        intro j hj
        simp [U,B,liftMask,← y,hj]
      have := card_le_card s
      rw [hh] at this
      omega
    by_cases z : b.2 = c.2
    · have s : S b.2 ⊆ U := by
        intro j hj
        simp [U,B,liftMask,← z,hj]
      have := card_le_card s
      rw [hh] at this
      omega
    exact hq _ _ _ x y z
  change (singles B T).card ≤ h + 3
  omega

end
end Amplify
