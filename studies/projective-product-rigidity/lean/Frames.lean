import Deficit

/-! # Centered coordinates for two rows or two columns -/
namespace Projective
open Finset
variable {I J : Type} {a p : ℝ} {u v w x : J → ℝ}

def Frame (u v : J → ℝ) (a p : ℝ) (w x : J → ℝ) : Prop :=
  0 < p ∧ (∀ t, 0 < w t) ∧ (∀ t, UnitBox (x t)) ∧
    (∀ t, u t = p * w t * (1+a*x t)) ∧ (∀ t, v t = w t * (1-a*x t))

/-- A frame whose labels are the two ends of the interval. -/
def Signs (x : J → ℝ) : Prop := ∀ t, x t = 1 ∨ x t = -1

def Split (x : J → ℝ) : Prop := Signs x ∧ (∃ t, x t = 1) ∧ (∃ t, x t = -1)

theorem sign_sq (h : Signs x) (i : J) : x i ^ 2 = 1 := by
  rcases h i with e|e <;> rw [e] <;> norm_num

theorem sign_box (h : Signs x) (i : J) : UnitBox (x i) := by
  rcases h i with e|e <;> norm_num [e,UnitBox]

theorem box_step (ha : Interior a) {s : ℝ} (h : UnitBox s) :
    0 < 1+a*s ∧ 0 < 1-a*s := by
  constructor <;> nlinarith [ha.1,ha.2,h.1,h.2]

theorem frame_of_bounds (ha : Interior a) (hp : 0 < p)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hl : ∀ i, p*(1-a)*v i ≤ (1+a)*u i) (hr : ∀ i, (1-a)*u i ≤ p*(1+a)*v i) :
    ∃ w x, Frame u v a p w x := by
  let w := fun i => (u i / p + v i)/2
  let x := fun i => (u i / p - v i) / (2*a*w i)
  have hw (i : J) : 0 < w i := half_pos (add_pos (div_pos (hu i) hp) (hv i))
  have h (i : J) : 0 < 2*a*w i := mul_pos (mul_pos (by norm_num) ha.1) (hw i)
  have e (i : J) : x i * (2*a*w i) = u i/p - v i := div_mul_cancel₀ _ (h i).ne'
  have f (i : J) : 2*w i = u i/p + v i := by unfold w; ring
  refine ⟨w,x,hp,hw,?_,?_,?_⟩
  · intro i
    constructor
    · apply (le_div_iff₀ (h i)).mpr
      unfold w
      field_simp
      linarith [hl i]
    · apply (div_le_iff₀ (h i)).mpr
      unfold w
      field_simp
      linarith [hr i]
  · intro i
    have h' : u i / p = w i * (1 + a*x i) := by linarith [e i, f i]
    rw [div_eq_iff hp.ne'] at h'
    rw [h']; ring
  · intro i
    linarith [e i, f i]

variable [Fintype J] [Nonempty J]

theorem frame_exists (ha : Interior a) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (h : ∀ i j, (1-a)^2 * (u i * v j) ≤ (1+a)^2 * (u j * v i)) :
    ∃ p w x, Frame u v a p w x := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => u i/v i) univ_nonempty
  have h1 : 0 < 1+a := by linarith [ha.1]
  have h2 : 0 < 1-a := by linarith [ha.2]
  let p := (1+a)*u j/((1-a)*v j)
  have hp : 0 < p := div_pos (mul_pos h1 (hu j)) (mul_pos h2 (hv j))
  refine ⟨p,frame_of_bounds ha hp hu hv ?_ ?_⟩
  · intro i
    have e := (div_le_div_iff₀ (hv j) (hv i)).mp (hj i (mem_univ i))
    have hj' := hv j
    unfold p
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left e h1.le]
  · intro i
    have hj' := hv j
    unfold p
    field_simp
    linarith [h i j]

theorem frame_rows {A : Matrix I J ℝ} (h : Cap A a) (ha : Interior a) (i j : I) :
    ∃ p w x, Frame (A i) (A j) a p w x :=
  frame_exists ha (h.1 i) (h.1 j) fun k l => sub_nonneg.mp (h.2.2.2 i j k l)

theorem frame_cols {B : Matrix J I ℝ} (h : Cap B a) (ha : Interior a) (k l : I) :
    ∃ p w x, Frame (fun i => B i k) (fun i => B i l) a p w x :=
  frame_exists ha (fun i => h.1 i k) (fun i => h.1 i l) fun i j => by
    rw [mul_comm (B j k)]
    exact sub_nonneg.mp (h.2.2.2 i j k l)

end Projective
