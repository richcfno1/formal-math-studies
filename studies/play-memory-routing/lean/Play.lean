import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace Memory
variable {ι : Type*}

structure Bank (ι : Type*) where
  r : ι → ℝ
  pos : ∀ i, 0 ≤ r i

namespace Bank
variable (R : Bank ι)

def step (p : ι → ℝ) (z : ℝ) (i : ι) :=
  min (z + R.r i) (max (z - R.r i) (p i))

def run (p : ι → ℝ) (w : List ℝ) := w.foldl R.step p

def seated (x : ℝ) (p : ι → ℝ) : Prop := ∀ i, x - R.r i ≤ p i ∧ p i ≤ x + R.r i

def regular (p : ι → ℝ) : Prop := ∀ i j, p i - p j ≤ |R.r i - R.r j|

theorem nil (p : ι → ℝ) : R.run p [] = p := rfl

theorem cons (p : ι → ℝ) (z : ℝ) (w : List ℝ) :
    R.run p (z :: w) = R.run (R.step p z) w := rfl

theorem append (p : ι → ℝ) (u v : List ℝ) :
    R.run p (u ++ v) = R.run (R.run p u) v := List.foldl_append

theorem seat (p : ι → ℝ) (z : ℝ) : R.seated z (R.step p z) := by
  intro i
  exact ⟨le_min (by linarith [R.pos i]) (le_max_left ..),min_le_left ..⟩

theorem resting {p : ι → ℝ} {x : ℝ} (h : R.seated x p) : R.step p x = p := by
  ext i
  rw [step,max_eq_right (h i).1,min_eq_right (h i).2]

theorem ascent (p : ι → ℝ) (z : ℝ) {i : ι} (h : p i ≤ z - R.r i) :
    R.step p z i = z - R.r i := by
  rw [step,max_eq_left h,min_eq_right (by linarith [R.pos i])]

theorem descent (p : ι → ℝ) (z : ℝ) {i : ι} (h : z + R.r i ≤ p i) :
    R.step p z i = z + R.r i := min_eq_left (h.trans (le_max_right ..))

theorem interpolate {p : ι → ℝ} {x y z : ℝ} (hp : R.seated x p)
    (h : (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x)) : R.step (R.step p y) z = R.step p z := by
  ext i
  obtain ⟨ha,hb⟩ := hp i
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have ht : max (y - R.r i) (p i) ≤ y + R.r i :=
      max_le (by linarith [R.pos i]) (by linarith)
    rw [step,step,step,min_eq_right ht,← max_assoc,
      max_eq_left (by linarith : y - R.r i ≤ z - R.r i)]
  · have ht : z - R.r i ≤ R.step p y i :=
      (show z - R.r i ≤ y - R.r i by linarith).trans (R.seat p y i).1
    rw [step,max_eq_right ht,step,step,max_eq_right (by linarith : y - R.r i ≤ p i),
      max_eq_right (by linarith : z - R.r i ≤ p i),← min_assoc,
      min_eq_left (by linarith : z + R.r i ≤ y + R.r i)]

theorem step_regular {p : ι → ℝ} (hp : R.regular p) (x : ℝ) :
    R.regular (R.step p x) := by
  intro i j
  have ha := hp i j
  obtain ⟨hh,hk⟩ := abs_sub_le_iff.mp (le_refl |R.r i - R.r j|)
  rw [sub_le_iff_le_add,step,step,add_min]
  apply le_min
  · exact (min_le_left ..).trans (by linarith)
  refine (min_le_right ..).trans ?_
  rw [add_max]
  exact max_le_max (by linarith) (by linarith)

theorem run_regular {p : ι → ℝ} (hp : R.regular p) (w : List ℝ) :
    R.regular (R.run p w) := by
  induction w generalizing p with
  | nil => exact hp
  | cons z _ ih => exact ih (R.step_regular hp z)

structure Tube where
  l : ι → ℝ
  u : ι → ℝ
  ok : l ≤ u
  lo : R.regular l
  hi : R.regular u

end Bank
end Memory
