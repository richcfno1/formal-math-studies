import Dual

noncomputable section
namespace Fusion
variable {ι : Type*}

variable [Fintype ι] (M : Mass ι) (G : Graph ι) (y x z : ι → ℝ)

def shift (q : Flow ι) (i : ι) := x i + divg q i / M.m i
def KKT (q : Flow ι) := G.tight q x ∧ y = shift M x q

def dist2 := ∑ i, M.m i * (x i - z i)^2 / 2
def objective := dist2 M y x + G.energy x

def solves := ∀ z, objective M G y x ≤ objective M G y z

theorem dist_pos : 0 ≤ dist2 M x z :=
  Finset.sum_nonneg fun i _ => by have := M.pos i; positivity

theorem dist_zero (h : dist2 M x z ≤ 0) : x = z := by
  have h' := le_antisymm h (dist_pos M x z)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun i => M.m i * (x i - z i)^2 / 2)
    (fun i _ => by have := M.pos i; positivity)).mp h'
  funext i
  have e := hz i (Finset.mem_univ _)
  simpa [(M.pos i).ne',sub_eq_zero] using e

theorem identity (q : Flow ι) :
    objective M G (shift M x q) z - objective M G (shift M x q) x =
      dist2 M x z + G.slack z q - G.slack x q := by
  have key : dist2 M (shift M x q) z - dist2 M (shift M x q) x =
      dist2 M x z + pair x (divg q) - pair z (divg q) := by
    simp only [dist2,shift,pair,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm := M.pos i
    field_simp
    ring
  unfold objective Graph.slack
  linarith only [key]

variable {M G y x} {q : Flow ι}

namespace KKT

theorem growth (h : KKT M G y x q) :
    dist2 M x z ≤ objective M G y z - objective M G y x := by
  rw [h.2,identity,(G.slack_zero x q h.1.1).mpr h.1,sub_zero]
  exact le_add_of_nonneg_right (G.slack_pos z q h.1.1)


theorem solves (h : KKT M G y x q) : solves M G y x :=
  fun v => sub_nonneg.mp ((dist_pos M x v).trans (h.growth v))


theorem only (h : KKT M G y x q) (hv : Fusion.solves M G y z) : x = z :=
  dist_zero M x z ((h.growth z).trans (sub_nonpos.mpr (hv x)))

end KKT

end Fusion
