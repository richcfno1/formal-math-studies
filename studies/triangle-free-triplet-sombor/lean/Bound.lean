import Bipartite

namespace Triple

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
local notation "N" => Fintype.card V

variable {s : ℕ}

def active (G : SimpleGraph V) := univ.filter (fun v => 0 < G.degree v)

theorem received (G : SimpleGraph V) (s : ℕ) :
    budget G (pay s G) = ((active G).card : ℝ) * price s := by
  rw [budget,← nsmul_eq_mul,←sum_const,active,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases d : 0 < G.degree x
  · rw [ite_eq_left d,pay]
    field_simp
  have j : G.degree x = 0 := by omega
  simp [j]

theorem firstBound (f : NoTriangle G) (l : Ceiling G s) :
    2 * TSO G ≤ budget G (bid s G) := by
  rw [wedges f,mul_sum]
  exact sum_le_sum (fun x _ => centersBound l x)

theorem firstExact (f : NoTriangle G) (l : Ceiling G s) (t : Tight G s) :
    2 * TSO G = budget G (bid s G) := by
  rw [wedges f,mul_sum]
  exact sum_congr rfl (fun x _ => centersExact l (tightSat t) x)

/-- An upper bound in terms of any upper bound s for the sum of
the endpoint degrees. Isolated vertices make no contribution. -/
theorem refined (h : 4 ≤ s) (f : NoTriangle G) (l : Ceiling G s) :
    2 * TSO G ≤ (active G).card * price s ∧
    (2 * TSO G = (active G).card * price s ↔ Tight G s) := by
  rw [←received]
  have j := firstBound f l
  obtain ⟨p,q⟩ := settle l h
  refine ⟨j.trans p,?_,?_⟩
  · intro g
    exact q.mp (le_antisymm p (g ▸ j : budget G (pay s G) ≤ budget G (bid s G)))
  intro t
  exact (firstExact f l t).trans (q.mpr t)

theorem whole (h : 4 ≤ N) :
    (N : ℝ)*price N = cap N := by
  have p : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold price
  field_simp

theorem lastBound (h : 4 ≤ N) (G : SimpleGraph V) :
    (active G).card * price N ≤ cap N := by
  rw [←whole (V:=V) h]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ (active G)) (pricePos h).le

theorem upper (h : 4 ≤ N) (f : NoTriangle G) :
    2 * TSO G ≤ cap N :=
  (refined h f (automatic f)).1.trans (lastBound h G)

theorem allActive (h : 4 ≤ N) (p : G.Connected) : active G = univ := by
  ext x
  obtain ⟨y,_,j⟩ := exists_mem_ne (s:=(univ : Finset V)) (by rw [card_univ]; omega) x
  obtain ⟨z,d⟩ := firstStep (p.preconnected x y) (Ne.symm j)
  simp [active,incident d]

theorem value (h : 4 ≤ N) (p : Balanced G) :
    2 * TSO G = cap N := by
  have f := bipartiteFree p
  have b := (refined h f (automatic f)).2.mpr (bipartiteTight p)
  rw [allActive h (bipartiteConnected h p),card_univ,whole (V:=V) h] at b
  exact b

end
end Triple
