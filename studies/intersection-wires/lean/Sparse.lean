import Transfer

/-! # Sparse integer output maps -/

namespace Wire

variable {E I J : Type} [Fintype E] [DecidableEq E]

def weight (w : List (E × ℤ)) (e : E) : ℤ :=
  (w.map fun t => if t.1 = e then t.2 else 0).sum

theorem weight_sum (w : List (E × ℤ)) (X : E → ℤ) :
    (∑ e : E, X e * weight w e) = (w.map fun t => X t.1 * t.2).sum := by
  induction w with
  | nil => simp [weight]
  | cons z w ih =>
    unfold weight at *
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih,
      mul_ite, mul_zero, Fintype.sum_ite_eq]

theorem sparse {p q : ℕ} (r : E → I) (s : E → J)
    (A : I → Fin p → ℤ) (B : J → Fin q → ℤ)
    (W : Fin p × Fin q → List (E × ℤ))
    (h : ∀ u v t, ((W t).map fun z => A (r z.1) u * B (s z.1) v * z.2).sum =
      if (u,v) = t then 1 else 0) :
    Extracts (Presentation.mk r s id) p q := by
  refine ⟨A, B, fun e t => weight (W t) e, ?_⟩
  intro u v t
  exact (weight_sum (W t) (fun e => A (r e) u * B (s e) v)).trans (h u v t)

theorem wires23 : Extracts edges 2 3 := by
  apply sparse a b ![![1,0], ![0,1], ![1,1]]
    (fun y v => if y = v then 1 else 0)
    (fun t => (![![[((0 : Fin 7), 1)], [(3, -1), (4, 1)], [(2, 1)]],
      ![[(0, -1), (1, 1)], [(3, 1)], [(5, 1)]]]) t.1 t.2)
  decide +kernel

end Wire
