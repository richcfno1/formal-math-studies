import Stability

/-!
# Chains of arbitrary length and dimensions

A chain is nonempty. Each adjacent pair can have its own intermediate
index type. The local conditions for equality use the individual factors
and sums over one such index type at a time.
-/
namespace Projective
variable {H I J K : Type}

/-- A nontrivial positive factor with an interior cross-ratio bound. -/
structure Layer (I J : Type) where
  data : Matrix I J ℝ
  rate : ℝ
  inside : Interior rate
  bound : Cap data rate

/-- A right-associated nonempty product with output column set `K`. -/
inductive Cascade (K : Type) : Type → Type 1
  | last {I : Type} (A : Layer I K) : Cascade K I
  | next {I J : Type} [Fintype J] [Nonempty J] (A : Layer I J) (C : Cascade K J) : Cascade K I

noncomputable def composite : {I : Type} → Cascade K I → Matrix I K ℝ
  | _, .last A => A.data
  | _, @Cascade.next _ _ _ _ _ A C => A.data * composite C

noncomputable def budget : {I : Type} → Cascade K I → ℝ
  | _, .last A => A.rate
  | _, @Cascade.next _ _ _ _ _ A C => A.rate * budget C

theorem cascade_cap (C : Cascade K I) :
    Interior (budget C) ∧ Cap (composite C) (budget C) := by
  induction C with
  | last A => exact ⟨A.inside,A.bound⟩
  | next A C ih =>
    exact ⟨interior_mul A.inside ih.1,product_cap A.inside ih.1 A.bound ih.2⟩

/-- The last layer supplies two columns. Each earlier layer has a two-class
form with its column labels supplied by the next layer. The free scale is
fixed by requiring unit total weight on every internal interface. -/
def carries (k l : K) : {I : Type} → Cascade K I → (I → ℝ) → (I → ℝ) → Prop
  | _, .last A, u, x => Split x ∧
      ∃ p, Frame (fun i => A.data i k) (fun i => A.data i l) A.rate p u x
  | _, @Cascade.next _ _ _ _ _ A C, u, x => Split x ∧ (∀ i, 0 < u i) ∧
      ∃ z v y, (∀ j, 0 < z j) ∧ (∀ i j, A.data i j = u i*z j*(1+A.rate*x i*y j)) ∧
        mass (link z v) = 1 ∧ moment (link z v) y = 0 ∧ carries k l C v y

theorem carries_iff (C : Cascade K I) (k l : K) (u x : I → ℝ) :
    carries k l C u x ↔ Split x ∧
      ∃ p, Frame (fun i => composite C i k) (fun i => composite C i l) (budget C) p u x := by
  induction C with
  | last A => rfl
  | @next I J _ _ A C ih =>
    obtain ⟨hb,hB⟩ := cascade_cap C
    rw [carries,composite,budget]
    constructor
    · rintro ⟨hx,hu,z,v,y,hz,h,h₁,h₂,ht⟩
      obtain ⟨hy,q,g⟩ := (ih v y).mp ht
      have e := pass_frame hu hz hx.1 hy.1 h g h₂
      simp only [h₁,mul_one] at e
      exact ⟨hx,q,e⟩
    · rintro ⟨hx,p,h⟩
      obtain ⟨q,v,y,g⟩ := frame_cols hB hb k l
      obtain ⟨z,hz,hy,hm,he⟩ := middle_shape A.inside hb A.bound h g hx
      refine ⟨hx,h.2.1,z,v,y,hz,he,?_,hm,(ih v y).mpr ⟨hy,q,g⟩⟩
      obtain ⟨i,hi⟩ := hx.2.1
      have e := pass_frame h.2.1 hz hx.1 hy.1 he g hm
      have h₁ := (e.2.2.2.2 i).symm.trans (h.2.2.2.2 i)
      have hp := (box_step (interior_mul A.inside hb) (sign_box hx.1 i)).2
      have h₂ : u i * mass (link z v) = u i := mul_right_cancel₀ hp.ne' h₁
      exact mul_left_cancel₀ (h.2.1 i).ne' (h₂.trans (mul_one _).symm)

/-- Equality for a product with at least two factors. No partial matrix
products occur in the right-hand criterion. -/
theorem cascade_equality [Fintype I] [Nonempty I] (A : Layer H I) (C : Cascade K I) :
    Exact (A.data * composite C) (A.rate * budget C) ↔
      ∃ i j k l p u v x, Frame (A.data i) (A.data j) A.rate p u x ∧
        moment (link u v) x = 0 ∧ carries k l C v x := by
  obtain ⟨hb,hB⟩ := cascade_cap C
  rw [exact_product_iff A.inside hb A.bound hB]
  constructor
  · rintro ⟨i,j,k,l,p,q,u,v,x,h,g,hx,hm⟩
    exact ⟨i,j,k,l,p,u,v,x,h,hm,(carries_iff C k l v x).mpr ⟨hx,q,g⟩⟩
  · rintro ⟨i,j,k,l,p,u,v,x,h,hm,hc⟩
    obtain ⟨hx,q,g⟩ := (carries_iff C k l v x).mp hc
    exact ⟨i,j,k,l,p,q,u,v,x,h,g,hx,hm⟩

end Projective
