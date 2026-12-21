import Weights
import Mathlib.Data.Finset.Max

/-! # Which information about the other row must be retained? -/

namespace BlockBound
open Finset
noncomputable section

variable {Ω I E : Type} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype E]

/-- We see our whole row, the other row's active positions and its
hits on our active positions. -/
def Visible (S C : Ω → Finset I) (f : Ω → Ω → ℝ) : Prop :=
  ∀ x y z, C y = C z → S y ∩ C x = S z ∩ C x → f x y = f x z

/-- Two draws on a common finite sample space. In either order, the local
view has the same law as under independent uniform sampling. -/
def Admissible (S C : Ω → Finset I) (l r : E → Ω) : Prop :=
  ∀ f : Ω → Ω → ℝ, Visible S C f →
    mean (fun e => f (l e) (r e)) = mean (fun p : Ω × Ω => f p.1 p.2) ∧
    mean (fun e => f (r e) (l e)) = mean (fun p : Ω × Ω => f p.1 p.2)

omit [Fintype I] in
theorem admissible_id (S C : Ω → Finset I) :
    Admissible S C (E := Ω × Ω) Prod.fst Prod.snd := by
  intro f _
  exact ⟨rfl, by rw [mean_pair (fun x y => f y x),mean_pair f,mean_swap]⟩

omit [Fintype Ω] in
theorem reveal_visible (S C : Ω → Finset I) (W : Ω → I → ℝ)
    (loc : ∀ x i, i ∉ C x → W x i = 0) :
    Visible S C (reveal S W) := by
  intro x y z _ h
  unfold reveal
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ C x
  · have e : i ∈ S y ↔ i ∈ S z := by
      simpa [hi] using (show i ∈ S y ∩ C x ↔ i ∈ S z ∩ C x by rw [h])
    simp only [absent,e]
  · rw [loc _ _ hi,zero_mul,zero_mul]

omit [Fintype I] in
theorem split_visible (S C : Ω → Finset I) (L : ℝ) (f : Ω → Ω → ℝ)
    (vis : Visible S C f) (h : ∀ x y, f x y + f y x ≤ L) :
    ∃ A B : Ω → Ω → ℝ, Visible S C A ∧ Visible S C B ∧
      (∀ x y, 0 ≤ A x y) ∧ (∀ x y, 0 ≤ B x y) ∧
      ∀ x y, L - f x y - f y x = A x y + B y x := by
  let D (x y : Ω) := univ.filter fun u => C u = C x ∧ S u ∩ C y = S x ∩ C y
  have self (x y) : x ∈ D x y := mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩
  have nn (x y) : (D x y).Nonempty := ⟨x,self x y⟩
  let M (x y) := (D x y).sup' (nn x y) (fun u => f u y)
  have hi (x y) : M x y + f y x ≤ L := by
    apply le_sub_iff_add_le.mp
    apply sup'_le
    intro u hu
    obtain ⟨_,e,d⟩ := mem_filter.mp hu
    apply le_sub_iff_add_le.mpr
    rw [← vis y u x e d]
    exact h _ _
  have sym (x y u v) (ex : C x = C u) (ey : C y = C v)
      (dx : S x ∩ C y = S u ∩ C v) (dy : S y ∩ C x = S v ∩ C u) :
      M x y = M u v := by
    have he : D x y = D u v := by
      ext a
      simp only [D,mem_filter]
      rw [dx,ey,ex]
    have lg (a) (ha : a ∈ D x y) : f a y = f a v := by
      rw [vis a y v ey]
      rw [(mem_filter.mp ha).2.1]
      exact dy.trans (by rw [ex])
    unfold M
    exact sup'_congr (nn x y) he lg
  refine ⟨(fun x y => M x y - f x y), (fun x y => L - M y x - f x y),
    ?_,?_,?_,?_,?_⟩
  · intro x y z e d
    dsimp only
    rw [vis x y z e d,sym x y x z rfl e (by rw [e]) d]
  · intro x y z e d
    dsimp only
    rw [vis x y z e d,sym y x z x e rfl d (by rw [e])]
  · intro x y
    exact sub_nonneg.mpr (le_sup' (fun u => f u y) (self x y))
  · intro x y
    linarith only [hi y x]
  · intro x y
    ring

end
end BlockBound
