import Strips

namespace Tagiuri
noncomputable section
open Finset
variable {q r i j : ℕ} {p t : List (ℤ × ℤ)} {x : ℤ}

def Covers (p : List Pair) (r : ℕ) :=
  ∀ i : ℕ, 0 < i → i ≤ r → ∃ x : ℤ, x ≠ 0 ∧ mult p x = i

def Model (p : List Pair) (r : ℕ) :=
  Cross p 0 (tri r) ∧ Covers p r ∧ ∀ x ∈ p.map offset, -(r:ℤ) ≤ x ∧ x ≤ r

def seed : List Pair := [(1,-2),(2,-5),(3,-4),(4,-1),(5,-6),(6,-3)]

theorem model_two : Model (turn 0 1 2) 2 := by
  refine ⟨turn_cross 0 1 2,?_,?_⟩
  · intro i a b
    rcases show i=1 ∨ i=2 by omega with rfl | rfl
    · exact ⟨-2,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
  · decide

theorem model_three : Model seed 3 := by
  refine ⟨?_,?_,?_⟩
  · unfold Cross
    constructor <;> decide
  · intro i a b
    rcases show i=1 ∨ i=2 ∨ i=3 by omega with rfl | rfl | rfl
    · exact ⟨-3,by decide,by decide⟩
    · exact ⟨3,by decide,by decide⟩
    · exact ⟨-1,by decide,by decide⟩
  · decide

def extend (p : List Pair) (r : ℕ) := p ++ turn (tri r) (r+1) (r+2)

theorem extend_mult (p : List Pair) (r : ℕ) (x : ℤ) :
    mult (extend p r) x = mult p x + ((if -((r:ℤ)+2)=x then r+1 else 0) +
      (if (r:ℤ)+1=x then r+2 else 0)) := by
  simp only [extend,mult_append,turn_mult,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

theorem extend_model (hp : Model p r) : Model (extend p r) (r+2) := by
  obtain ⟨h,c,b⟩ := hp
  have zd (x : ℤ) (hx : x < -(r:ℤ) ∨ (r:ℤ) < x) : mult p x=0 := by
    apply List.count_eq_zero_of_not_mem
    intro a
    have := b x a
    omega
  refine ⟨?_,?_,?_⟩
  · rw [tri_step]
    apply merge h
    rw [zero_add]
    exact turn_cross _ _ _
  · intro i hi hi'
    rcases show i≤r ∨ i=r+1 ∨ i=r+2 by omega with a|rfl|rfl
    · obtain ⟨x,hx,e⟩ := c i hi a
      have := b x (List.count_pos_iff.mp (show 0 < mult p x by omega))
      refine ⟨x,hx,?_⟩
      rw [extend_mult]
      split_ifs <;> omega
    · refine ⟨-((r:ℤ)+2),by omega,?_⟩
      rw [extend_mult,zd _ (by omega)]
      split_ifs <;> omega
    · refine ⟨(r:ℤ)+1,by omega,?_⟩
      rw [extend_mult,zd _ (by omega)]
      split_ifs <;> omega
  · intro x hx
    have e : 0 < mult (extend p r) x := List.count_pos_iff.mpr hx
    by_contra a
    rw [extend_mult,zd _ (by omega)] at e
    split_ifs at e <;> omega

def stages : ℕ → List Pair
| 0 => turn 0 1 2
| 1 => seed
| k+2 => extend (stages k) (k+2)

theorem stages_model (k : ℕ) : Model (stages k) (k+2) := by
  induction k using Nat.twoStepInduction with
  | zero => exact model_two
  | one => exact model_three
  | more k h _ => exact extend_model h

end
end Tagiuri
