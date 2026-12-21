import Blanks
import Cover
import Mathlib.Order.WithBot

/-! # Strict transfer by adjoining one empty symbol -/

namespace StrictMajority
open Finset
open scoped Classical

variable {I L J : Type}

def liftFamily (A : L → Family I) : WithBot L → Family I :=
  WithBot.recBotCoe {fun _ => false} A

theorem lift_positive (A : L → Family I) (hA : ∀ l, 0 < (A l).card) :
    ∀ l, 0 < (liftFamily A l).card := by
  intro l
  cases l using WithBot.recBotCoe with
  | bot => exact card_pos.mpr (singleton_nonempty _)
  | coe l => exact hA l

theorem lift_closed [SemilatticeSup L] (A : L → Family I)
    (hc : ∀ a b, ∀ x ∈ A a, ∀ y ∈ A b, join x y ∈ A (a ⊔ b)) :
    ∀ a b, ∀ x ∈ liftFamily A a, ∀ y ∈ liftFamily A b, join x y ∈ liftFamily A (a ⊔ b) := by
  intro a b x hx y hy
  cases a using WithBot.recBotCoe with
  | bot =>
    have he : x = fun _ => false := mem_singleton.mp hx
    rw [bot_sup_eq,he,show join (fun _ => false) y = y by funext i; simp [join]]
    exact hy
  | coe a =>
    cases b using WithBot.recBotCoe with
    | bot =>
      have he : y = fun _ => false := mem_singleton.mp hy
      rw [sup_bot_eq,he,show join x (fun _ => false) = x by funext i; simp [join]]
      exact hx
    | coe b =>
      rw [← WithBot.coe_sup]
      exact hc a b x hx y hy

theorem lift_log (A : L → Family I) (t : J → L) (r : ℕ) (j : Option (Fin r × J)) :
    sizeLog (liftFamily A (addBlank ⊥ (fun a => (t a : WithBot L)) r j)) =
    addBlank 0 (fun a => sizeLog (A (t a))) r j := by
  cases j with
  | none =>
    change Real.log (({fun _ => false} : Family I).card : ℝ) = 0
    simp
  | some j => rfl

theorem lift_mass (A : L → Family I) (t : J → L) (r : ℕ) (i : I) (j : Option (Fin r × J)) :
    mass (liftFamily A (addBlank ⊥ (fun a => (t a : WithBot L)) r j)) i =
    addBlank 0 (fun a => mass (A (t a)) i) r j := by
  cases j with
  | none =>
    change mass ({fun _ => false} : Family I) i = 0
    simp [mass,freq]
  | some j => rfl

theorem Bound.strict [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype L] [SemilatticeSup L] (h : Bound 1 2)
    (A : L → Family I) (t : J → L)
    (hc : ∀ a b, ∀ x ∈ A a, ∀ y ∈ A b, join x y ∈ A (a ⊔ b))
    (hA : ∀ l, 0 < (A l).card)
    (hu : ∃ j, ∃ x ∈ A (t j), ∃ i, x i = true)
    (g : J → J → ℝ)
    (hg : ∀ j k l, t j ≤ l → t k ≤ l → sizeLog (A l) ≤ g j k)
    (hlt : (∑ j, ∑ k, g j k) < (Fintype.card J : ℝ) * ∑ j, sizeLog (A (t j))) :
    ∃ i, (Fintype.card J : ℝ) < 2 * ∑ j, mass (A (t j)) i := by
  let _ : Fintype (WithBot L) := inferInstanceAs (Fintype (Option L))
  obtain ⟨l₀,_,hm⟩ := univ.exists_max_image (fun l => sizeLog (liftFamily A l))
    (univ_nonempty (α := WithBot L))
  let M := sizeLog (liftFamily A l₀)
  obtain ⟨r,hr,hgap⟩ := blank_gap _ g M hlt
  let w := addBlank ⊥ (fun a => (t a : WithBot L)) r
  have hused : ∃ j, ∃ x ∈ liftFamily A (w j), ∃ i, x i = true := by
    obtain ⟨j,hj⟩ := hu
    exact ⟨some (⟨0,hr⟩,j),hj⟩
  have hbound : ∀ j k l, w j ≤ l → w k ≤ l →
      sizeLog (liftFamily A l) ≤ pairBlank M g r j k := by
    intro j k l hj hk
    cases j with
    | none => exact hm l (mem_univ _)
    | some j =>
      cases k with
      | none => exact hm l (mem_univ _)
      | some k =>
        cases l using WithBot.recBotCoe with
        | bot => exact (WithBot.not_coe_le_bot _ hj).elim
        | coe l => exact hg j.2 k.2 l (WithBot.coe_le_coe.mp hj) (WithBot.coe_le_coe.mp hk)
  have hh := h.shuffle _ w (lift_closed A hc) (lift_positive A hA) hused
    (pairBlank M g r) hbound
  simp only [w, lift_log, lift_mass] at hh
  obtain ⟨i,hi⟩ := hh hgap
  exact ⟨i,lt_of_not_ge fun he => (blank_strict _ r he).not_ge hi⟩

end StrictMajority
