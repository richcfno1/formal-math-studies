import Bound

namespace Triple

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
local notation "N" => Fintype.card V

theorem sharp (h : 4 ≤ N) (f : NoTriangle G) :
    2 * TSO G = cap N ↔ Balanced G := by
  refine ⟨fun j => ?_,value h⟩
  have p := refined h f (automatic f)
  have e : 2 * TSO G = (active G).card * price N :=
    le_antisymm p.1 ((lastBound h G).trans j.ge)
  have c : 0 < cap N := by
    obtain ⟨u,v,_⟩ := pieces h
    exact rawPos u v
  have l : 0 < (active G).card := by
    by_contra k
    have d : (active G).card = 0 := by omega
    rw [j,d,Nat.cast_zero,zero_mul] at e
    exact c.ne' e
  obtain ⟨u,hu⟩ := card_pos.mp l
  have b := (mem_filter.mp hu).2
  rw [←card_neighborFinset_eq_degree] at b
  obtain ⟨v,hv⟩ := card_pos.mp b
  exact rigidity f (p.2.mp e) ((mem_neighborFinset _ _ _).mp hv)

theorem maximum (h : 4 ≤ N) (f : NoTriangle G) {B : SimpleGraph V} (q : Balanced B) :
    TSO G ≤ TSO B ∧ (TSO G = TSO B ↔ Balanced G) := by
  have p := upper h f
  have t := value h q
  refine ⟨by linarith,?_,?_⟩
  · intro j
    exact (sharp h f).mp (by rw [j,t])
  intro s
  linarith [value h s]

theorem answer : Conjecture := by
  intro n h
  obtain ⟨B,b⟩ := construct (Fin n)
  have u : 4 ≤ Fintype.card (Fin n) := by simpa
  refine ⟨B,bipartiteConnected u b,bipartiteFree b,b,?_⟩
  exact fun _ _ f => (maximum u f b).1

end
end Triple
