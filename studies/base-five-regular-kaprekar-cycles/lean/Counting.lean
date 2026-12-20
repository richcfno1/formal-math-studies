import Fixed

noncomputable section
namespace Kaprekar
open Finset


/-- Count a relation with exactly one partner on both sides. -/
theorem matching {α β : Type} {R : α → β → Prop}
    (a : ∀ x, ∃! y, R x y) (b : ∀ y, ∃! x, R x y) : Nat.card α = Nat.card β := by
  choose f g using fun x => (a x).exists
  apply Nat.card_eq_of_bijective f
  constructor
  · intro x y p
    exact (b (f y)).unique (p ▸ g x) (g y)
  intro y
  obtain ⟨x,t⟩ := (b y).exists
  exact ⟨x,(a x).unique (g x) t⟩

abbrev Pairs (r : ℕ) := {d : ℕ × ℕ // 3*d.1 + 2*d.2 + 6 ≤ r}

variable {r : ℕ}

instance finite_pairs : Finite (Pairs r) := by
  let f : Pairs r → Fin r × Fin r := fun p =>
    (⟨p.val.1,by have := p.property; omega⟩,⟨p.val.2,by have := p.property; omega⟩)
  apply Finite.of_injective f
  intro p q e
  apply Subtype.ext
  exact Prod.ext (congrArg (fun a => a.1.val) e) (congrArg (fun a => a.2.val) e)

def splitPairs (r : ℕ) : Pairs r ⊕ Fin ((r-1)/2) → Pairs (r+3)
  | .inl ⟨(a,b),h⟩ => ⟨(a+1,b),by simp only at h ⊢; omega⟩
  | .inr i => ⟨(0,i.val),by have := i.isLt; simp only; omega⟩

theorem split_bijective (r : ℕ) : Function.Bijective (splitPairs r) := by
  constructor
  · rintro (⟨⟨a,b⟩,h⟩|x) (⟨⟨c,d⟩,e⟩|y) <;> simp [splitPairs,Fin.ext_iff,Subtype.mk.injEq]
  rintro ⟨⟨a,b⟩,h⟩
  simp only at h
  cases a with
  | zero => exact ⟨.inr ⟨b,by omega⟩,rfl⟩
  | succ a => exact ⟨.inl ⟨(a,b),by simp only; omega⟩,rfl⟩

theorem three_more (r : ℕ) :
    Nat.card (Pairs (r+3)) = Nat.card (Pairs r) + (r-1)/2 := by
  rw [← Nat.card_eq_of_bijective _ (split_bijective r),Nat.card_sum,Nat.card_fin]

theorem six_more (h : r%2=1) : Nat.card (Pairs (r+6)) = Nat.card (Pairs r) + r := by
  rw [show r+6=r+3+3 by omega,three_more,three_more]
  omega

theorem count_pairs (h : r%2=1) :
    Nat.card (Pairs r) = (r-3)^2 / 12 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases v : r<6
    · have : IsEmpty (Pairs r) := ⟨by rintro ⟨_,e⟩; omega⟩
      have t : (r-3)^2<12 := by nlinarith [show r-3 ≤ 2 by omega]
      simp [Nat.div_eq_of_lt t]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 6 ≤ r)
    have o : n%2=1 := by omega
    rw [six_more o,ih _ (by omega) o]
    by_cases p : n<3
    · rw [show n=1 by omega]
      decide
    have t : (n+6-3)^2 = (n-3)^2 + 12*n := by
      have w : n+6-3 = n-3+6 := by omega
      rw [w]
      nlinarith [show n-3+3=n by omega]
    rw [t,Nat.add_mul_div_left _ _ (by decide)]

end Kaprekar
