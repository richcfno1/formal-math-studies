import Canonical

namespace Triple

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
local notation "N" => Fintype.card V

def HasCut (G : SimpleGraph V) :=
  ∃ A : Finset V, ∀ u v, G.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A)

theorem noInside (f : NoTriangle G) {u v : V}
    (a : u ∈ G.neighborFinset x) (b : v ∈ G.neighborFinset x) (d : G.Adj u v) : False :=
  f x u v ((mem_neighborFinset _ _ _).mp a) d ((mem_neighborFinset _ _ _).mp b).symm

theorem fullEdge (f : NoTriangle G) (d : G.Adj x y)
    (t : G.degree x + G.degree y = N) : HasCut G := by
  have j : G.neighborFinset y = (G.neighborFinset x)ᶜ := by
    apply eq_of_subset_of_card_le (separate f d)
    rw [card_compl,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree]
    omega
  refine ⟨G.neighborFinset x,?_⟩
  intro u v a
  by_cases p : u ∈ G.neighborFinset x
  · exact Or.inl ⟨p,fun q => noInside f p q a⟩
  refine Or.inr ⟨p,?_⟩
  by_contra q
  exact noInside f (x:=y) (by rw [j]; exact mem_compl.mpr p)
    (by rw [j]; exact mem_compl.mpr q) a

theorem noCut (f : NoTriangle G) (p : ¬ HasCut G) : Ceiling G (N-1) := by
  intro u v d
  have a := limits f d
  have b : G.degree u + G.degree v ≠ N := fun t => p (fullEdge f d t)
  omega

theorem radGrow {m x : ℕ} (p : 0 < x) (q : x < m) :
    g m x ≤ g (m+1:ℕ) x := by
  have h : (x:ℝ) < m := by exact_mod_cast q
  have j : 1 ≤ (x:ℝ) := by exact_mod_cast p
  unfold g rad
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply Real.sqrt_le_sqrt
  push_cast
  nlinarith

theorem growth {m : ℕ} (h : 4 ≤ m) : price m < price (m+1) := by
  let i := m/2
  let j := m-i
  have a : Split m i j := Or.inl ⟨rfl,rfl⟩
  have t := a.total
  have p : 0 < i := by unfold i; omega
  have q : 0 < j := by unfold j i; omega
  have u : i+j ≤ m+1 := by omega
  have v : 4 ≤ m+1 := by omega
  have r := edgePrice v p q u
  have d : ¬Split (m+1) i j := fun b => by have := b.total; omega
  have y := lt_of_le_of_ne r (fun k => d (equality v p q u k))
  have z := lt_of_le_of_lt (add_le_add (radGrow p (show i < m by omega))
    (radGrow q (show j < m by omega))) y
  rw [exactPrice h a] at z
  exact lt_of_mul_lt_mul_right z (by unfold charge; positivity)

theorem nonBipartite (h : 5 ≤ N) (f : NoTriangle G) (p : ¬ HasCut G) :
    2*TSO G ≤ (N:ℝ)*price (N-1) ∧ (N:ℝ)*price (N-1) < cap N := by
  have j : 4 ≤ N-1 := by omega
  have q := growth j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at q
  constructor
  · exact (refined j f (noCut f p)).1.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ (active G)) (pricePos j).le)
  rw [←whole (V:=V) (by omega)]
  exact mul_lt_mul_of_pos_left q (by exact_mod_cast (show 0 < N by omega))

end
end Triple
