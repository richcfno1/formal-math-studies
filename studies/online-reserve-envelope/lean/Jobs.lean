import Envelope
/-! Jobs are written newest first. A rule sees the past and current job.
An offline allocation may choose all splits in hindsight. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

structure Job (ι : Type*) where
  E : Finset ι
  work : ℝ
  available : E.Nonempty
  pos : 0 ≤ work

structure Valid (j : Job ι) (x : ι → ℝ) : Prop where
  pos : ∀ i, 0 ≤ x i
  out : ∀ i ∉ j.E, x i = 0
  exact_work : total x = j.work

structure Rule (ι : Type*) [Fintype ι] where
  split : List (Job ι) → Job ι → ι → ℝ
  valid : ∀ h j, Valid j (split h j)

def residual (R : Rule ι) (a : ι → ℝ) : List (Job ι) → ι → ℝ
  | [] => a
  | j :: h => fun i => residual R a h i - R.split h j i

inductive Allocation : List (Job ι) → (ι → ℝ) → Prop
  | empty : Allocation [] (fun _ => 0)
  | step {j : Job ι} {h : List (Job ι)} {x y : ι → ℝ} :
      Allocation h x → Valid j y → Allocation (j :: h) (fun i => x i + y i)

def Feasible (β : ℕ → ℝ) (h : List (Job ι)) : Prop :=
  ∃ x, Allocation h x ∧ ∀ S : Finset ι, amt x S ≤ quota β S.card

def pressure (S : Finset ι) : List (Job ι) → ℝ
  | [] => 0
  | j :: h => pressure S h + if j.E ⊆ S then j.work else 0

variable {j : Job ι} {h : List (Job ι)}

theorem valid_inside (hx : Valid j x) (hs : j.E ⊆ S) :
    amt x S = j.work := by
  rw [← hx.exact_work]
  exact sum_subset (subset_univ S) (fun i _ hi => hx.out i (mt (@hs i) hi))

theorem step_amt (R : Rule ι) (a : ι → ℝ) (h : List (Job ι)) (hs : j.E ⊆ S) :
    amt (residual R a (j :: h)) S = amt (residual R a h) S - j.work := by
  rw [residual,amt,sum_sub_distrib,← valid_inside (R.valid h j) hs]
  rfl

theorem residual_step (R : Rule ι) (a : ι → ℝ) (h : List (Job ι)) (j : Job ι) (i : ι) :
    residual R a (j :: h) i ≤ residual R a h i :=
  sub_le_self _ ((R.valid h j).pos i)

theorem residual_bound (R : Rule ι) (a : ι → ℝ) (h : List (Job ι)) (i : ι) :
    residual R a h i ≤ a i := by
  induction h with
  | nil => exact le_rfl
  | cons j h ih => exact (residual_step R a h j i).trans ih

theorem allocated (R : Rule ι) (a : ι → ℝ) (h : List (Job ι)) :
    Allocation h (fun i => a i - residual R a h i) := by
  induction h with
  | nil =>
    simp only [residual,sub_self]
    exact Allocation.empty
  | cons j h ih =>
    rw [show (fun i => a i - residual R a (j :: h) i) =
        (fun i => a i - residual R a h i + R.split h j i) by
      funext i; rw [residual]; ring]
    exact Allocation.step ih (R.valid h j)

theorem allocated_pressure (hx : Allocation h x) (S : Finset ι) :
    pressure S h ≤ amt x S := by
  induction hx with
  | empty => simp [pressure,amt]
  | @step j h x y _ hy ih =>
    rw [pressure,amt,sum_add_distrib]
    refine add_le_add ih ?_
    split
    · exact (valid_inside hy ‹_›).ge
    · exact sum_nonneg fun i _ => hy.pos i

theorem full_pressure (hx : Allocation h x) : pressure univ h = total x := by
  induction hx with
  | empty => simp [pressure,total,amt]
  | @step j h x y _ hy ih =>
    rw [pressure,ite_eq_left (subset_univ _),ih,total,total,amt,amt,
      sum_add_distrib,← hy.exact_work]
    rfl

theorem pressure_bound (hf : Feasible β h) (S : Finset ι) :
    pressure S h ≤ quota β S.card := by
  obtain ⟨x,hx,hb⟩ := hf
  exact (allocated_pressure hx S).trans (hb S)

theorem total_bound (R : Rule ι) (a : ι → ℝ) (hf : Feasible β h) :
    tail a β (Fintype.card ι) ≤ total (residual R a h) := by
  have ht := pressure_bound hf univ
  rw [full_pressure (allocated R a h),total,amt,sum_sub_distrib,card_univ] at ht
  rw [tail_top]
  unfold total amt
  linarith only [ht]

end Reserve
