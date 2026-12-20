import Strict
import Signs

/-! # Applying the strict transfer to fibers of a union homomorphism -/

namespace StrictMajority
open Finset

variable {I L : Type} [Fintype L] [DecidableEq L] (F : Family I)
  (t : (I → Bool) → L)

theorem by_label (f : L → ℝ) :
    (∑ a : F, f (t a.val)) = ∑ l, ((slice F t l).card : ℝ) * f l := by
  rw [univ_eq_attach, sum_attach F (fun x => f (t x)),
    ← sum_fiberwise F t (fun x => f (t x))]
  refine sum_congr rfl fun l _ => ?_
  unfold slice
  rw [sum_congr (s₂ := F.filter fun x => t x = l) (g := fun _ => f l) rfl
    (fun x hx => congrArg f (mem_filter.mp hx).2), sum_const, nsmul_eq_mul]

theorem pairs_by_label (g : L → L → ℝ) :
    (∑ a : F, ∑ b : F, g (t a.val) (t b.val)) =
      ∑ l, ∑ k, ((slice F t l).card : ℝ) * (slice F t k).card * g l k := by
  rw [by_label F t (fun l => ∑ b : F, g l (t b.val))]
  refine sum_congr rfl fun l _ => ?_
  simp only [by_label F t (g l),mul_sum,mul_assoc]

theorem mass_by_label (hp : ∀ l, 0 < (slice F t l).card) (i : I) :
    (∑ a : F, mass (slice F t (t a.val)) i) = freq F i := by
  rw [by_label F t (fun l => mass (slice F t l) i)]
  have h : (∑ l, freq (slice F t l) i) = freq F i := by
    simpa only [freq, slice, sum_boole, Nat.cast_id] using
      sum_fiberwise F t (fun x => if x i = true then (1 : ℕ) else 0)
  rw [← h, Nat.cast_sum]
  apply sum_congr rfl
  intro l _
  rw [mass, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hp l).ne')]

variable [SemilatticeSup L]

omit [Fintype L] in
theorem slices_closed (hc : ∀ x ∈ F, ∀ y ∈ F, join x y ∈ F)
    (ht : ∀ x y, t (join x y) = t x ⊔ t y) :
    ∀ a b, ∀ x ∈ slice F t a, ∀ y ∈ slice F t b, join x y ∈ slice F t (a ⊔ b) := by
  intro a b x hx y hy
  obtain ⟨h1,rfl⟩ := mem_filter.mp hx
  obtain ⟨h2,rfl⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hc x h1 y h2,ht x y⟩

theorem Bound.projection [Fintype I] [DecidableEq I] (h : Bound 1 2)
    (hc : ∀ x ∈ F, ∀ y ∈ F, join x y ∈ F)
    (hu : ∃ x ∈ F, ∃ i, x i = true)
    (ht : ∀ x y, t (join x y) = t x ⊔ t y) (hd : Decrease F t) :
    ∃ i, F.card < 2 * freq F i := by
  obtain ⟨hp,g,hg,hlt⟩ := hd
  let w := fun a : F => t a.val
  have hh : ∃ a : F, ∃ x ∈ slice F t (w a), ∃ i, x i = true := by
    obtain ⟨x,hx,hi⟩ := hu
    exact ⟨⟨x,hx⟩,x,mem_filter.mpr ⟨hx,rfl⟩,hi⟩
  have hs := h.strict (slice F t) w (slices_closed F t hc ht) hp hh
    (fun a b => g (w a) (w b)) (fun a b => hg _ _)
  unfold w at hs
  rw [pairs_by_label F t g, by_label F t (fun l => sizeLog (slice F t l)),
    Fintype.card_coe] at hs
  obtain ⟨i,hi⟩ := hs hlt
  rw [mass_by_label F t hp] at hi
  exact ⟨i, by exact_mod_cast hi⟩

end StrictMajority
