import Position

namespace Minnie
open Multiset
noncomputable section
open scoped Classical

variable {n : ℕ}

def halves (X : Pos) : ℕ := (X.map (fun a => a/2)).sum
def allEven (X : Pos) := ∀ a∈X, a%2=0
def TypeTwo (X : Pos) := (halves X % 2=1 ↔ allEven X)

variable {a b c m r : ℕ} {X Y H J : Pos}

@[simp] theorem halves_zero : halves 0=0 := by simp [halves]
@[simp] theorem halves_cons (a : ℕ) (X : Pos) : halves (a ::ₘ X) = a/2+halves X := by
  simp [halves]
@[simp] theorem even_cons : allEven (a ::ₘ X) ↔ a%2=0 ∧ allEven X := by
  simp [allEven]
@[simp] theorem even_nil : allEven 0 := by simp [allEven]
@[simp] theorem not_nil : ¬ TypeTwo 0 := by simp [TypeTwo]

theorem toggle (b : ℕ) (X : Pos) : TypeTwo ((b+2) ::ₘ X) ↔ ¬ TypeTwo (put b X) := by
  rcases b with _|b
  · by_cases h : allEven X <;> simp [TypeTwo,h] <;> omega
  rw [put_pos (by omega)]
  have m : (b+1+2)%2=(b+1)%2 := by omega
  by_cases h : allEven X <;> by_cases k : (b+1)%2=0 <;>
    simp only [TypeTwo,even_cons,halves_cons,m,h,k,false_and,and_false,true_and,iff_true,
      iff_false] <;> omega

theorem toggle_two (X : Pos) : TypeTwo (2 ::ₘ X) ↔ ¬ TypeTwo X := toggle 0 X
theorem same_four (X : Pos) : TypeTwo (4 ::ₘ X) ↔ TypeTwo X := by
  by_cases h : allEven X <;> simp [TypeTwo,h]

theorem five_halves (h : Uniform 5 X) : halves X %2=0 := by
  induction X using Multiset.induction_on with
  | empty => rfl
  | cons a X ih =>
    obtain ⟨rfl,hx⟩ := uniform_cons.mp h
    rw [halves_cons]
    have := ih hx
    omega
theorem some_not_five (e : X ≠ 0) (t : ¬TypeTwo X) : ∃ a ∈ X, a≠5 := by
  by_contra! h
  have g := five_halves h
  obtain ⟨m,Y,rfl,_⟩ := split_min e
  have u := h m (by simp)
  apply t
  rw [TypeTwo,even_cons]
  omega

theorem descend_two (h : AtLeast 2 ((b+2) ::ₘ X))
    (f : 3 ∉ (b+2) ::ₘ X) :
    AtLeast 2 (put b X) := by
  have a := (floor_cons.mp h).2
  simp only [mem_cons] at f
  by_cases e : b=0
  · simpa [e] using a
  rw [put_pos (by omega)]
  exact floor_cons.mpr ⟨by omega,a⟩

theorem no_three (f : 3 ∉ (b+2) ::ₘ X) (e : b+2≠5) : 3 ∉ put b X := by
  simp only [mem_cons] at f
  by_cases g : b=0
  · rw [g,put_zero]
    exact fun h => f (.inr h)
  rw [put_pos (by omega),mem_cons]
  exact fun h => h.elim (fun _ => by omega) (fun a => f (.inr a))

structure Results (n : ℕ) : Prop where
  oneWin : ∀ {X : Pos}, 1+X.sum=n → AtLeast 1 X → X.sum%2=0 → N (1 ::ₘ X)
  oneLose : ∀ {X : Pos}, 1+X.sum=n → X.sum%2=1 → N X → P (1 ::ₘ X)
  oddTail : ∀ {a : ℕ} {X : Pos}, a+X.sum=n → 2≤a → AtLeast a X → X.sum%2=1 → N (a ::ₘ X)
  fours : ∀ {X : Pos}, 3+X.sum=n → Uniform 4 X → N (3 ::ₘ X)
  twoLose : ∀ {X : Pos}, 2+X.sum=n → AtLeast 2 X → 3∉X → X.sum%2=0 → TypeTwo X → P (2 ::ₘ X)
  twoWin : ∀ {X : Pos}, 2+X.sum=n → AtLeast 2 X → X.sum%2=0 → (3∈X ∨ ¬TypeTwo X) → N (2 ::ₘ X)
  threeLose : ∀ {X : Pos}, 3+X.sum=n → AtLeast 6 X → X.sum%2=0 → ¬TypeTwo X → N X → P (3 ::ₘ X)
  large : ∀ {a : ℕ} {X : Pos}, a+X.sum=n → 4≤a → AtLeast a X → AtLeast 6 X → N (a ::ₘ X)
  twoTail : ∀ {X : Pos}, X.sum=n → AtLeast 2 X → 3∉X → X.sum%2=0 → TypeTwo X → N X

abbrev Earlier (n : ℕ) := ∀ m, m<n → Results m

end
end Minnie
