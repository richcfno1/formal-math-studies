import Gradient
import Moments

/-! Every current assigning total weight one to the cycle has the same
mean and an explicit finite-time error relative to the corrected variance. -/
open Finset Real
noncomputable section
namespace RingFlow
variable {ι : Type} [Fintype ι] [Nonempty ι]

variable {P : Profile ι} {B : Rates ι} (C : Clock P B) {e : ι → ℝ}

def variance (C : Clock P B) (e : ι → ℝ) (n : ℕ) :=
  paths C e n (fun _ _ x => x^2)

def rate (C : Clock P B) := C.t*noise P B-C.t^2

theorem unit_gradient (h : Cycle P) (he : ∑ i, e i = 1) (B : Rates ι) :
    ∃ g, e = change P (inc P B) g := gradient h (unit_sum P (potential P B)) he

theorem unit_mean (h : Cycle P) (he : ∑ i, e i = 1) (n : ℕ) :
    paths C e n (fun _ _ x => x) = 0 := by
  obtain ⟨g,rfl⟩ := unit_gradient h he B
  rw [telescope,path_sub,path_add,centered,final_law,start_law,zero_add,sub_self]

theorem shift_square {q s R : ℝ} (hq : q^2 ≤ R) (hs : 0 < s) (x : ℝ) :
    |(x+q)^2-x^2| ≤ (1/s)*x^2+(s+1)*R := by
  have h : (s+1)*q^2 ≤ (s+1)*R := mul_le_mul_of_nonneg_left hq (by positivity)
  apply le_trans _ (add_le_add_right h _)
  rw [abs_sub_le_iff]
  constructor <;> field_simp
  · linarith only [sq_nonneg (x-s*q)]
  linarith only [sq_nonneg (x+s*q),mul_nonneg hs.le (sq_nonneg q)]

theorem deviation (h : Cycle P) (he : ∑ i, e i = 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, ∀ s : ℝ, 0 < s →
      |variance C e n - n*rate C| ≤ (1/s)*(n*rate C)+(s+1)*R := by
  obtain ⟨g,rfl⟩ := unit_gradient h he B
  obtain ⟨z,_,hz⟩ := exists_max_image univ (fun z : ι × ι => (g z.2-g z.1)^2) univ_nonempty
  let R := (g z.2-g z.1)^2
  refine ⟨R,sq_nonneg _,?_⟩
  intro n s hs
  let f : Test ι := fun i j x => (x+g j-g i)^2
  let u : Test ι := fun _ _ x => x^2
  let w : Test ι := fun _ _ x => (1/s)*x^2+(s+1)*R
  have hh (i j x) : |f i j x-u i j x| ≤ w i j x := by
    unfold f
    rw [add_sub_assoc]
    exact shift_square (hz (i,j) (mem_univ _)) hs x
  have hu : paths C (inc P B) n u = n * rate C := second C n
  have hw : paths C (inc P B) n w = (1/s)*(n*rate C)+(s+1)*R := by
    unfold w
    rw [path_add,path_mul,mass,second]
    rfl
  unfold variance
  rw [telescope,← hw,← hu,abs_sub_le_iff,← path_sub,← path_sub]
  exact ⟨path_mono C _ _ _ _ (fun i j x => (abs_sub_le_iff.mp (hh i j x)).1),
    path_mono C _ _ _ _ (fun i j x => (abs_sub_le_iff.mp (hh i j x)).2)⟩

end RingFlow
