import Rate

noncomputable section
namespace Dispersion
open Finset


variable {d e : Track} {x z : ℕ}

theorem Pair.interval (u : Pair d e) (x z : ℕ) :
    settled d x * (z+1) < (x+1)*(settled d z + 1) := by
  have v := u.cross z (settled d z)
  have h : z+1 ≤ settled e (settled d z) := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h) (u.cross x (settled d z)).2

def lo (d : Seq) (x : ℕ) : ℝ := d x / ((x:ℝ)+1)
def hi (d : Seq) (x : ℕ) : ℝ := ((d x:ℝ)+1) / ((x:ℝ)+1)

def angle (d : Track) := sSup (Set.range (lo (settled d)))

theorem Pair.sep (u : Pair d e) (x z : ℕ) : lo (settled d) x < hi (settled d) z := by
  unfold lo hi
  rw [div_lt_div_iff₀ (by positivity) (by positivity),mul_comm _ ((x:ℝ)+1)]
  exact_mod_cast u.interval x z

theorem Pair.sandwich (u : Pair d e) (x : ℕ) :
    lo (settled d) x ≤ angle d ∧ angle d ≤ hi (settled d) x := by
  have a : hi (settled d) x ∈ upperBounds (Set.range (lo (settled d))) := by
    rintro _ ⟨y,rfl⟩
    exact (u.sep y x).le
  exact ⟨le_csSup ⟨_,a⟩ (Set.mem_range_self x),csSup_le (Set.range_nonempty _) a⟩

theorem Pair.pos (u : Pair d e) : 0 < angle d := by
  let x := settled e 0
  have a : 0 < settled d x := (u.cross x 0).1.mpr le_rfl
  exact lt_of_lt_of_le (by unfold lo; positivity) (u.sandwich x).1

def down (θ : ℝ) (x : ℕ) := ⌊((x:ℝ)+1)*θ⌋₊
def up (θ : ℝ) (x : ℕ) := ⌈((x:ℝ)+1)*θ⌉₊ - 1
def integrate (d : Seq) (n : ℕ) := n+1+area d n

def rank (θ : ℝ) := integrate (down θ)
def leftRank (θ : ℝ) := integrate (up θ)

theorem Pair.interpret (u : Pair d e) :
    settled d = down (angle d) ∨ settled d = up (angle d) := by
  by_cases h : ∀ x, angle d < hi (settled d) x
  · left
    funext x
    have a := (u.sandwich x).1
    have b := h x
    unfold lo at a
    unfold hi at b
    rw [div_le_iff₀ (by positivity),mul_comm] at a
    rw [lt_div_iff₀ (by positivity),mul_comm] at b
    have := u.pos
    exact ((Nat.floor_eq_iff (by positivity : 0 ≤ ((x:ℝ)+1)*angle d)).mpr ⟨a,b⟩).symm
  right
  push Not at h
  obtain ⟨z,hz⟩ := h
  funext x
  have a := (u.sep x z).trans_le hz
  have b := (u.sandwich x).2
  unfold lo at a
  unfold hi at b
  rw [div_lt_iff₀ (by positivity),mul_comm] at a
  rw [le_div_iff₀ (by positivity),mul_comm] at b
  have t : ⌈((x:ℝ)+1)*angle d⌉₊ = settled d x+1 := by
    apply (Nat.ceil_eq_iff (by omega)).mpr
    simpa using And.intro a b
  rw [up,t,Nat.add_sub_cancel]

theorem recover (r : Seq) (h : R r) : integrate (gap r) = r := by
  funext i
  exact (h.total i).symm

theorem gap_integral (d : Seq) : gap (integrate d) = d := by
  funext i
  rw [gap,integrate,integrate,area_succ]
  omega

end Dispersion
