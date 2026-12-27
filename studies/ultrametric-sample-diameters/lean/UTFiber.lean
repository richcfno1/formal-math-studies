import UTPool
import Mathlib.SetTheory.Cardinal.Finite

/-! # Exact fibers of marginal sample-diameter laws -/

namespace TreeD
open Finset
noncomputable section

theorem count_histories {s : Stock} {P : Pool} {t : ℕ} (hp : Tracks P s t) (T : Schedule) :
    (histories P t T).card = weight s T := by
  induction T generalizing s P t with
  | nil => simp [histories,weight]
  | cons p T ih =>
    rw [histories,weight,card_biUnion]
    · calc
        _ = ∑ _ ∈ options P p, weight (step s p) T := by
          apply sum_congr rfl
          intro D hd
          rw [card_image_of_injective _ (show Function.Injective (List.cons D) from fun _ _ h => (List.cons.inj h).2)]
          exact ih (tracking hp hd)
        _ = _ := by rw [sum_const,count_options hp]; rfl
    intro D _ E _ hne
    apply disjoint_left.mpr
    intro L hl hr
    obtain ⟨L,_,rfl⟩ := mem_image.mp hl
    obtain ⟨M,_,h⟩ := mem_image.mp hr
    exact hne (List.cons.inj h).1.symm

theorem cardinal (T : Schedule) : (trees T).card = weight blank T :=
  count_histories (s := blank) (P := start) (t := 1) (by simp [Tracks,blank,start]) T

theorem realization {n : ℕ} {T : Schedule} (h : Complete n T) : (trees T).Nonempty := by
  rw [← card_pos,cardinal]
  exact positive h.2.1

/-- The leaves are unlabeled. Internal ranks are 1, ..., n-1.
Children of equal size are unordered. -/
structure Ranked (n : ℕ) where
  schedule : Schedule
  record : History
  complete : Complete n schedule
  membership : record ∈ trees schedule

variable {n : ℕ}

def Same (x y : Ranked n) := ∀ k : ℕ, 0 < k → jumps x.schedule k = jumps y.schedule k

def Small (x y : Ranked n) :=
  jumps x.schedule 2 = jumps y.schedule 2 ∧ jumps x.schedule 3 = jumps y.schedule 3

theorem small_iff (x y : Ranked n) : Small x y ↔ x.schedule = y.schedule := by
  constructor
  · exact fun h => recover_schedule (ordered_all x.complete.2.1)
      (ordered_all y.complete.2.1) h.1 h.2
  · intro h
    simp [Small,h]

theorem sufficient (x y : Ranked n) : Small x y ↔ Same x y := by
  rw [small_iff]
  exact ⟨fun h _ _ => by rw [h],fun h => (small_iff x y).mp ⟨h 2 (by decide),h 3 (by decide)⟩⟩

def fiberEquiv (x : Ranked n) : {y : Ranked n // Same x y} ≃ ↥(trees x.schedule) where
  toFun y := ⟨y.val.record,by
    rw [(small_iff x y.val).mp ((sufficient x y.val).mpr y.property)]
    exact y.val.membership⟩
  invFun r := ⟨⟨x.schedule,r.val,x.complete,r.property⟩,fun _ _ => rfl⟩
  left_inv := by
    rintro ⟨y,h⟩
    have he := (small_iff x y).mp ((sufficient x y).mpr h)
    apply Subtype.ext
    cases x
    cases y
    simp only at he
    subst_vars
    rfl
  right_inv _ := rfl

def ambiguity (x : Ranked n) := Nat.card {y : Ranked n // Same x y}

theorem formula (x : Ranked n) : ambiguity x = weight blank x.schedule := by
  rw [ambiguity,Nat.card_congr (fiberEquiv x),Nat.card_eq_fintype_card,Fintype.card_coe,cardinal]

theorem weight_one {s : Stock} {T : Schedule} (h : legal s T) :
    weight s T = 1 ↔
      (∀ A p B, T = A ++ p::B → factor (endStock s A) p = 1) := by
  induction T generalizing s with
  | nil =>
    simp [weight]
  | cons p T ih =>
    rw [legal] at h
    rw [weight,show ∀ a b : ℕ, a*b=1 ↔ a=1 ∧ b=1 from by
      intro a b
      constructor
      · intro e
        have := Nat.le_mul_of_pos_right a (show 0 < b by by_contra! hh; simp [show b=0 by omega] at e)
        have := Nat.le_mul_of_pos_left b (show 0 < a by by_contra! hh; simp [show a=0 by omega] at e)
        have h1 : a ≠ 0 := by intro h; simp [h] at e
        have h2 : b ≠ 0 := by intro h; simp [h] at e
        omega
      · rintro ⟨rfl,rfl⟩;rfl,ih h.2]
    constructor
    · rintro ⟨h1,h2⟩ (_|⟨q,A⟩) a B e
      · simp only [List.nil_append,List.cons.injEq] at e
        rw [← e.1]
        exact h1
      · simp only [List.cons_append,List.cons.injEq] at e
        rw [← e.1]
        exact h2 A a B e.2
    intro H
    exact ⟨H [] p T rfl,fun A a B e => H (p::A) a B (by rw [e];rfl)⟩

theorem unique_rule (x : Ranked n) : ambiguity x = 1 ↔
    ∀ A p B, x.schedule = A ++ p::B → factor (endStock blank A) p = 1 := by
  rw [formula,weight_one x.complete.2.1]

end
end TreeD
