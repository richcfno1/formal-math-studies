import Transfer

/-! # Projection and symmetry of the two input dimensions -/

namespace Wire

variable {E I J K : Type} [Fintype E]

theorem smaller {P : Presentation E I J K} {m n p q : ℕ}
    (w : Extracts P m n) (hp : p ≤ m) (hq : q ≤ n) : Extracts P p q := by
  obtain ⟨A, B, C, w⟩ := w
  refine ⟨fun i u => A i (Fin.castLE hp u), fun j v => B j (Fin.castLE hq v),
    fun e t => C e (Fin.castLE hp t.1, Fin.castLE hq t.2), ?_⟩
  rintro u v ⟨x,y⟩
  rw [w]
  simp [Prod.mk.injEq, Fin.ext_iff]

theorem swap {r s : E → I} (σ : E ≃ E)
    (hr : ∀ e, r e = s (σ e)) (hs : ∀ e, s e = r (σ e))
    {p q} (h : Extracts (Presentation.mk r s id) p q) :
    Extracts (Presentation.mk r s id) q p := by
  obtain ⟨A, B, C, h⟩ := h
  refine ⟨B, A, fun e t => C (σ e) t.swap, ?_⟩
  rintro u v ⟨x,y⟩
  specialize h v u (y,x)
  simp only [eval, id_eq, Prod.swap_prod_mk, Prod.mk.injEq] at *
  simp only [and_comm (a := u = x)]
  rw [← h]
  apply Fintype.sum_equiv σ
  intro e
  rw [hr e, hs e, mul_comm (B _ _) (A _ _)]

def flipEdge : Fin 7 → Fin 7 := ![0,2,1,3,5,4,6]

def mirror : Fin 7 ≃ Fin 7 where
  toFun := flipEdge
  invFun := flipEdge
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem swap_once {p q} (h : Extracts edges p q) : Extracts edges q p := by
  exact swap (r := a) (s := b) mirror (by decide) (by decide) h

theorem swap_twice {p q} (h : Extracts (square edges) p q) :
    Extracts (square edges) q p := by
  exact swap (r := (square edges).first) (s := (square edges).second)
    (mirror.prodCongr mirror) (by decide +kernel) (by decide +kernel) h

end Wire
