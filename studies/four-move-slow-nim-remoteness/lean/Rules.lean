import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Push

namespace Slow

/-- Skip a pile or spend one token from it. The index counts spent tokens. -/
inductive Step : Nat → List Nat → List Nat → Prop
  | nil : Step 0 [] []
  | skip {k x y} (a : Nat) (s : Step k x y) : Step k (a::x) (a::y)
  | take {k x y} (a : Nat) (s : Step k x y) : Step (k+1) ((a+1)::x) (a::y)

def Move (k : Nat) (x y : List Nat) := 0 < k ∧ Step k x y

/-- Entrywise comparison, with equal lengths required. -/
def Below (y x : List Nat) := List.Forall₂ (· ≤ ·) y x

variable {x y z : List Nat} {k m d r : Nat}

theorem Step.spend (h : Step k x y) : y.sum + k = x.sum := by
  induction h with
  | nil => rfl
  | skip _ _ ih | take _ _ ih => simp only [List.sum_cons]; omega

theorem Step.length (h : Step k x y) : y.length = x.length := by
  induction h <;> simp_all

theorem Step.zero (h : Step 0 x y) : y=x := by
  induction x generalizing y with
  | nil => cases h; rfl
  | cons a x ih =>
    cases h with
    | skip _ h => rw [ih h]

theorem Step.ident (x : List Nat) : Step 0 x x := by
  induction x with
  | nil => exact .nil
  | cons a _ ih => exact .skip a ih

/-- Surviving positions after deleting r pairs of Smith labels. -/
def live (k : Nat) : Nat → List Nat → Prop
  | 0, _ => True
  | r+1, x =>
    live k r x ∧ (∃ y, Move k x y ∧ live k r y) ∧
      ∀ y, Move k x y → live k r y → ∃ z, Move k y z ∧ live k r z

def sink (k r : Nat) (x : List Nat) :=
  live k r x ∧ ∀ y, Move k x y → ¬live k r y

def prior (k r : Nat) (x : List Nat) :=
  live k r x ∧ ∃ y, Move k x y ∧ sink k r y

def Smith (k m : Nat) (x : List Nat) :=
  if m % 2 = 0 then sink k (m/2) x else prior k (m/2) x

theorem round_rule : live k (r+1) x ↔ live k r x ∧ ¬sink k r x ∧ ¬prior k r x := by
  rw [live, sink, prior]
  simp only [sink,not_and, not_exists, not_not, not_forall]
  grind

theorem earlier {i : Nat} (le : i ≤ r) (h : live k r x) : live k i x := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (round_rule.mp h).1

theorem live_bound (h : live k r x) : r ≤ x.sum := by
  induction r generalizing x with
  | zero => omega
  | succ r ih =>
    rw [live] at h
    obtain ⟨y,⟨hk,t⟩,hy⟩ := h.2.1
    have := ih hy
    have := t.spend
    omega

theorem exists_label (k : Nat) (x : List Nat) : ∃ m, Smith k m x := by
  classical
  have ex : ∃ r, ¬ live k (r+1) x := ⟨x.sum,fun h => by have := live_bound h; omega⟩
  let r := Nat.find ex
  have a : live k r x := by
    by_cases h : r=0
    · rw [h,live]; trivial
    have b : ¬¬live k (r-1+1) x := Nat.find_min ex (show r-1 < Nat.find ex by change r-1<r; omega)
    rw [Nat.sub_add_cancel (by omega)] at b
    exact not_not.mp b
  have b : ¬ live k (r+1) x := Nat.find_spec ex
  rw [round_rule] at b
  by_cases t : sink k r x
  · exact ⟨2*r,by simpa [Smith] using t⟩
  · have u : prior k r x := by by_contra e; exact b ⟨a,t,e⟩
    exact ⟨2*r+1,by rw [Smith,ite_eq_right (by omega),show (2*r+1)/2=r by omega]; exact u⟩

theorem in_round (h : Smith k m x) : live k (m/2) x ∧ ¬live k (m/2+1) x := by
  rw [Smith] at h
  rw [round_rule]
  split at h
  · exact ⟨h.1,fun e => e.2.1 h⟩
  · exact ⟨h.1,fun e => e.2.2 h⟩

theorem unique_label (h : Smith k m x) (e : Smith k d x) : m=d := by
  have eq : d/2=m/2 := by
    have a := in_round h
    have b := in_round e
    by_contra ht
    rcases lt_or_gt_of_ne ht with t|t
    · exact b.2 (earlier t a.1)
    · exact a.2 (earlier t b.1)
  have no (u : sink k (m/2) x) (v : prior k (m/2) x) : False := by
    obtain ⟨y,l,q⟩ := v.2
    exact u.2 y l q.1
  rw [Smith] at h e
  rw [eq] at e
  split at h <;> split at e <;> first | omega | exact (no h e).elim | exact (no e h).elim

noncomputable def remoteness (k : Nat) (x : List Nat) : Nat := by
  classical
  exact Nat.find (exists_label k x)

theorem labelled : remoteness k x = m ↔ Smith k m x := by
  classical
  have h : Smith k (remoteness k x) x := Nat.find_spec (exists_label k x)
  exact ⟨fun e => e ▸ h,unique_label h⟩

def Critical (k m : Nat) (x : List Nat) :=
  remoteness k x = m ∧ ∀ y, Below y x → remoteness k y = m → y=x

def Claim :=
  ∀ n k m : Nat, 0 < k → k < n → ∀ x : List Nat, x.length = n → Critical k m x →
    k*m ≤ x.sum ∧ x.sum < k*(m+1) ∧ ∀ a ∈ x, a ≤ m

end Slow
