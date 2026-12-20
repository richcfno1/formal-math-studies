import Masks
import Rules

namespace Slow

def caps (bs : List Nat) := bs ++ [1,1,1,1]

def address : List Nat → List Nat → Nat
  | [], x => x.sum
  | b::bs, v::xs => v + (b+1)*address bs xs
  | _::_, [] => 0

variable {x y z bs : List Nat} {k n : Nat}

theorem below_self (x : List Nat) : Below x x := by
  induction x with
  | nil => exact .nil
  | cons a _ ih => exact .cons (le_refl a) ih

theorem downward (u : Below x z) (h : Step k x y) : Below y z := by
  induction h generalizing z with
  | nil => exact u
  | skip _ _ ih =>
    cases u with
    | cons f t => exact .cons f (ih t)
  | take _ _ ih =>
    cases u with
    | cons f t => exact .cons (by omega) (ih t)

theorem sum_bound (u : Below x z) : x.sum ≤ z.sum := by
  induction u with
  | nil => exact le_rfl
  | cons f _ ih => exact Nat.add_le_add f ih

theorem same_total (u : Below x z) (h : x.sum=z.sum) : x=z := by
  induction u with
  | nil => rfl
  | cons f t ih =>
    have := sum_bound t
    simp only [List.sum_cons] at h
    exact congrArg₂ List.cons (by omega) (ih (by omega))

/-- On binary piles every number from 0 to the total can be spent. -/
theorem binary (u : Below x (List.replicate n 1)) (h : k≤x.sum) :
    ∃ y, Step k x y := by
  induction n generalizing x k with
  | zero =>
    have a : x = [] := List.forall₂_nil_right_iff.mp u
    rw [a] at h ⊢
    rw [show k=0 by simpa using h]
    exact ⟨[],.nil⟩
  | succ n ih =>
    rw [List.replicate_succ] at u
    cases u with
    | @cons a _ xs _ f t =>
      rw [List.sum_cons] at h
      by_cases q : k≤xs.sum
      · obtain ⟨y,g⟩ := ih t q
        exact ⟨_,.skip a g⟩
      · have av : a=1 := by omega
        have eq : k=xs.sum+1 := by omega
        obtain ⟨y,g⟩ := ih t (le_refl _)
        rw [av,eq]
        exact ⟨_,.take 0 g⟩

theorem width_step (b : Nat) (bs : List Nat) : width (b::bs) = (b+1)*width bs := by
  simp only [width,radix]
  ring

theorem address_lt (h : Below x (caps bs)) : address bs x < width bs := by
  induction bs generalizing x with
  | nil =>
    have i := sum_bound h
    change x.sum ≤ 4 at i
    change x.sum < 5
    omega
  | cons b bs ih =>
    cases h with
    | cons f g =>
      rw [width_step,address]
      exact scaled (Nat.lt_succ_of_le f) (ih g)

theorem last_iff (h : Below x (caps bs)) :
    address bs x = width bs - 1 ↔ x = caps bs := by
  induction bs generalizing x with
  | nil =>
    change x.sum = 4 ↔ x = [1,1,1,1]
    exact ⟨same_total h,by rintro rfl; rfl⟩
  | cons b bs ih =>
    cases h with
    | @cons v _ xs _ f g =>
      have low := address_lt g
      have sub : (b+1)*(address bs xs+1)≤(b+1)*width bs := Nat.mul_le_mul_left _ low
      have eq := ih g
      rw [address,width_step]
      change _ ↔ v::xs=b::caps bs
      rw [List.cons.injEq,←eq]
      constructor
      · intro e
        have t : v=b := by rw [Nat.mul_succ] at sub;omega
        have r : (b+1)*(address bs xs+1) = (b+1)*width bs := by
          rw [Nat.mul_succ] at sub ⊢;omega
        have s := Nat.eq_of_mul_eq_mul_left (show 0<b+1 by omega) r
        exact ⟨t,by omega⟩
      · rintro ⟨v',e⟩
        rw [← show address bs xs+1=width bs by omega,Nat.mul_succ]
        omega

end Slow
