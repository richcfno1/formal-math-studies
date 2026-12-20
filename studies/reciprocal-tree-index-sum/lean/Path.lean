import Root
import Point

namespace Gao

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem pathDegrees (n : ℕ) [DecidableRel (pathGraph n).Adj] (x : Fin n) : (pathGraph n).degree x ≤ 2 := by
  rw [← card_neighborFinset_eq_degree]
  let f : Fin n → Bool := fun y => decide (x.val < y.val)
  have h : Set.InjOn f (↑((pathGraph n).neighborFinset x)) := by
    intro u hu v hv h
    simp only [Finset.mem_coe,mem_neighborFinset,pathGraph_adj] at hu hv
    apply Fin.ext
    simp [f] at h
    omega
  have p := Finset.card_le_univ (((pathGraph n).neighborFinset x).image f)
  simpa [Finset.card_image_of_injOn h] using p

def profile (n : ℕ) (a b : ℝ) := ((n:ℝ)-1)*a+n*b

namespace Rooted

variable (R : Rooted G)
include R

theorem incidence (a b : ℝ) :
    ∑ v ∈ R.tail, (a + b*(1/(G.degree (R.par v):ℝ) + 1/(G.degree v:ℝ))) =
      profile (Fintype.card V) a b := by
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,
    R.degrees (fun v => 1/(G.degree v:ℝ))]
  have c (v : V) : (G.degree v:ℝ)*(1/G.degree v:ℝ)=1 := by
    have : 0 < (G.degree v:ℝ) := by exact_mod_cast R.pos v
    field_simp
  simp only [c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h : (R.tail.card:ℝ) + 1 = Fintype.card V := by exact_mod_cast R.sizeTail
  unfold profile
  rw [← h]
  ring

theorem pathBounds :
    profile (Fintype.card V) (77/40) (-11/20) ≤ ti F G ∧
    ti (recip F) G ≤ profile (Fintype.card V) (4/11) (4/11) := by
  rw [R.total sym,R.total sym.reciprocal,← R.incidence,← R.incidence]
  constructor <;> apply Finset.sum_le_sum <;> intro v h
  · have l := (point (R.parLarge (Finset.mem_erase.mp h).1) (R.pos v)).1
    unfold L at l
    linarith
  have u := (point (R.parLarge (Finset.mem_erase.mp h).1) (R.pos v)).2
  unfold U at u
  linarith

theorem pathEquality (d : ∀ v, G.degree v ≤ 2) :
    profile (Fintype.card V) (77/40) (-11/20) = ti F G ∧
    ti (recip F) G = profile (Fintype.card V) (4/11) (4/11) := by
  rw [R.total sym,R.total sym.reciprocal,← R.incidence,← R.incidence]
  constructor <;> apply Finset.sum_congr rfl <;> intro v h
  · have l := (pathPoint (R.parLarge (Finset.mem_erase.mp h).1) (R.pos v) (d _) (d _)).1
    unfold L at l
    linarith
  have u := (pathPoint (R.parLarge (Finset.mem_erase.mp h).1) (R.pos v) (d _) (d _)).2
  unfold U at u
  linarith

end Rooted

theorem pathValues (n : ℕ) (h : 3 ≤ n) :
    profile n (77/40) (-11/20) = ti F (pathGraph n) ∧
    ti (recip F) (pathGraph n) = profile n (4/11) (4/11) := by
  obtain ⟨r⟩ := rootExists ((isTree_pathGraph (n:=n)).mpr (by omega)) (by simpa)
  simpa using r.pathEquality (@pathDegrees n (fun _ _ => Classical.propDecidable _))

end
end Gao
