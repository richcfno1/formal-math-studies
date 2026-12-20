import Interval

namespace FibTrees
noncomputable section
open scoped goldenRatio
open Real
variable {p q x y z : Point} {d : Bool}

def build (p : Point) : List Bool → Point
| [] => p
| d::w => up d (build p w)

theorem path_build (p : Point) (w : List Bool) : Path p (build p w) := by
  induction w with
  | nil => exact .root _
  | cons d w ih => exact .more d ih

theorem encode (h : Path x p) : ∃ w, build x w=p := by
  induction h with
  | root => exact ⟨[],rfl⟩
  | more d _ ih =>
    obtain ⟨w,rfl⟩ := ih
    exact ⟨d::w,rfl⟩

theorem build_append (p : Point) (u v : List Bool) :
    build p (u++v) = build (build p v) u := by
  induction u with
  | nil => rfl
  | cons d w ih => rw [List.cons_append,build,ih,build]

theorem nonnegative (h : Inside p) (a : 0 ≤ p.1) (b : 0 ≤ p.2) :
    Path pivot p := by
  obtain ⟨i,j⟩ := p
  change 0 ≤ i at a
  change 0 ≤ j at b
  obtain ⟨u,v⟩ := h
  change 0 < (i:ℝ)+j*φ at u
  change (i:ℝ)+j*φ < 1+2*φ at v
  have f := one_lt_goldenRatio
  have g := goldenRatio_lt_two
  have ai : (0:ℝ) ≤ i := by exact_mod_cast a
  have t : j<3 := by
    by_contra! e
    have : (3:ℝ) ≤ j := by exact_mod_cast e
    nlinarith
  rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl
  · have lo : 0 < i := by simp at u;exact u
    have hi : i<5 := by
      have : (i:ℝ)<5 := by push_cast at v;linarith
      exact_mod_cast this
    rcases show i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with rfl|rfl|rfl|rfl
    · exact path_build pivot [true,false]
    · exact path_build pivot [false,true]
    · exact path_build pivot [false,false,true,false]
    · exact path_build pivot [false,false,false,false,false]
  · have hi : i<3 := by
      have : (i:ℝ)<3 := by push_cast at v;linarith
      exact_mod_cast this
    rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
    · exact .root _
    · exact path_build pivot [false]
    · exact path_build pivot [false,false,false]
  · have hi : i<1 := by
      have : (i:ℝ)<1 := by push_cast at v;linarith
      exact_mod_cast this
    obtain rfl : i=0 := by omega
    exact path_build pivot [false,false]

def height (p : Point) := (p.1-p.2).natAbs

theorem toward (p : Point) (h : Inside p) : Path pivot p := by
  by_cases both : 0≤p.1 ∧ 0≤p.2
  · exact nonnegative h both.1 both.2
  have bad : ¬ (p.1≤0 ∧ p.2≤0) := by
    rintro ⟨x,y⟩
    have a : (p.1:ℝ)≤0 := by exact_mod_cast x
    have b : (p.2:ℝ)≤0 := by exact_mod_cast y
    exact h.1.not_ge (add_nonpos a (mul_nonpos_of_nonpos_of_nonneg b goldenRatio_pos.le))
  rcases lt_trichotomy (val p) φ with a|a|a
  · exact trans (toward (R p) (inside_R h a)) (step p true)
  · rw [eq_pivot a]
    exact .root _
  · exact trans (toward (L p) (inside_L h a)) (step p false)
termination_by height p
decreasing_by all_goals simp only [height,R,L]; omega

theorem strip_iff (p : Point) : Inside p ↔ Path pivot p :=
  ⟨toward p,preserved middle⟩

end
end FibTrees
