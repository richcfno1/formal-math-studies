import Ample
namespace Twins
open Finset
variable {r M n : ℕ} {X : Input r M}

def fibre {α : Type} [Fintype α] (f : α → ℕ) (i : ℕ) := univ.filter fun j => f j=i

structure Runs (X : Input r M) (n : ℕ) where
  index : Fin n → ℕ
  mono : Monotone index
  bound : ∀ j, index j<r
  size : ∀ i : Fin (r-1), (fibre index i.val).card=2*(X i).val+1

def cap (X : Input r M) (i : ℕ) :=
  if h : i<r-1 then 2*(X ⟨i,h⟩).val+1 else 0

def start (X : Input r M) (j : ℕ) := ∑ i ∈ range j, cap X i

theorem start_succ (X : Input r M) (i : ℕ) :
    start X (i+1) = start X i + cap X i := sum_range_succ _ _

theorem start_mono (X : Input r M) : Monotone (start X) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [start_succ]
  omega

theorem start_bound (X : Input r M) (j : ℕ) : start X j ≤ j*(2*M) := by
  induction j with
  | zero => simp [start]
  | succ i ih =>
    rw [start_succ,Nat.add_mul,Nat.one_mul]
    apply Nat.add_le_add ih
    unfold cap
    split <;> omega

theorem run_exists (X : Input r M) (hr : 0<r) (h : r*(2*M)≤n) :
    Nonempty (Runs X n) := by
  let F := start X
  have mono : Monotone F := start_mono X
  have a (p : Fin n) : ∃ i, r-1≤i ∨ p.val < F (i+1) := ⟨r-1,.inl le_rfl⟩
  let f := fun p : Fin n => Nat.find (a p)
  have fb (p : Fin n) : f p ≤ r-1 := Nat.find_min' (a p) (.inl le_rfl)
  have upper (p : Fin n) : r-1≤f p ∨ p.val < F (f p+1) := Nat.find_spec (a p)
  have lower (p : Fin n) : F (f p) ≤ p.val := by
    by_cases t : f p=0
    · simp [t,F,start]
    have e : f p-1 < Nat.find (a p) := show f p-1 < f p by omega
    have d := Nat.find_min (a p) e
    change ¬(r-1≤ f p-1 ∨ p.val < F (f p-1+1)) at d
    rw [Nat.sub_add_cancel (by omega : 1≤f p)] at d
    omega
  refine ⟨f,?_,fun p => by have := fb p; omega,?_⟩
  · intro p q pq
    exact Nat.find_min' (a p) ((upper q).imp_right fun t => lt_of_le_of_lt pq t)
  intro i
  have I : (fibre f i.val).image Fin.val = Ico (F i.val) (F (i.val+1)) := by
    ext j
    rw [mem_Ico]
    constructor
    · intro g
      obtain ⟨p,d,rfl⟩ := mem_image.mp g
      have eq := (mem_filter.mp d).2
      have b := upper p
      rw [←eq]
      exact ⟨lower p,by omega⟩
    · rintro ⟨b,c⟩
      have d := (start_bound X (i.val+1)).trans
        ((Nat.mul_le_mul_right (2*M) (show i.val+1≤r by omega)).trans h)
      let p : Fin n := ⟨j,lt_of_lt_of_le c d⟩
      have g : f p ≤ i.val := Nat.find_min' (a p) (.inr c)
      have e : f p = i.val := by
        by_contra! w
        have m := mono (show f p+1≤i.val by omega)
        have u := upper p
        have : p.val=j := rfl
        omega
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  have e := congrArg card I
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at e
  unfold F at e
  rw [start_succ,Nat.add_sub_cancel_left,cap,dite_eq_left i.isLt] at e
  exact e

end Twins
