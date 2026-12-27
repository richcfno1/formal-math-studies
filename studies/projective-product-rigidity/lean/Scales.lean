import Supremum

/-! # Which interfaces can be tuned by a positive diagonal? -/
namespace Projective
open Matrix Finset
variable {I J K : Type} {A : Matrix I J ℝ} {B : Matrix J K ℝ}
  {a b : ℝ} {d : J → ℝ}

theorem stretch_cap (hd : ∀ i, 0 < d i) (ha : Cap A a) : Cap (stretch A d) a := by
  refine ⟨pos_stretch ha.1 hd,ha.2.1,ha.2.2.1,?_⟩
  intro i j k l
  rw [gap_stretch]
  exact mul_nonneg (mul_pos (hd k) (hd l)).le (ha.2.2.2 i j k l)

theorem undo_scale (hd : ∀ i, 0 < d i) :
    stretch (stretch A d) (fun i => (d i)⁻¹) = A := by
  ext i j
  simp [stretch,mul_assoc,(hd j).ne']

theorem stretch_exact (hd : ∀ i, 0 < d i) :
    Exact (stretch A d) a ↔ Exact A a := by
  have step {D : Matrix I J ℝ} {u : J → ℝ} (hu : ∀ i, 0 < u i) (he : Exact D a) :
      Exact (stretch D u) a := by
    obtain ⟨hc,i,j,k,l,h⟩ := he
    exact ⟨stretch_cap hu hc,i,j,k,l,by rw [gap_stretch,h,mul_zero]⟩
  refine ⟨fun h => ?_,step hd⟩
  simpa only [undo_scale hd] using step (fun i => inv_pos.mpr (hd i)) h

variable [Fintype J]

theorem pull_scale (A : Matrix I J ℝ) (B : Matrix J K ℝ) (v : K → ℝ) :
    A * stretch B v = stretch (A*B) v := by
  ext i k
  simp [Matrix.mul_apply,stretch,sum_mul,mul_assoc]

theorem stretch_rank (A : Matrix I J ℝ) (hd : ∀ i, 0 < d i) :
    (stretch A d).rank = A.rank := by
  classical
  have step (M : Matrix I J ℝ) (v : J → ℝ) : (stretch M v).rank ≤ M.rank := by
    have he : stretch M v = M * diagonal v := by
      ext i j
      simp [stretch]
    rw [he]
    exact rank_mul_le_left _ _
  apply (step A d).antisymm
  simpa only [undo_scale hd] using step (stretch A d) (fun i => (d i)⁻¹)

/-- Any genuine split can be balanced with strictly positive weights. -/
theorem balance_any {x : J → ℝ} (hx : Split x) :
    ∃ z, (∀ i, 0 < z i) ∧ moment z x = 0 := by
  let P := univ.filter (fun i => x i = 1)
  let N := univ.filter (fun i => x i ≠ 1)
  obtain ⟨hs,⟨p,hp⟩,⟨q,hq⟩⟩ := hx
  have hP : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨p,by simp [P,hp]⟩)
  have hN : 0 < (N.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨q,by norm_num [N,hq]⟩)
  let z := fun i => if x i = 1 then (N.card : ℝ) else (P.card : ℝ)
  refine ⟨z,fun i => by unfold z; split <;> assumption,?_⟩
  have he (i : J) : z i*x i =
      (if x i = 1 then (N.card : ℝ) else 0) - (if x i ≠ 1 then (P.card : ℝ) else 0) := by
    rcases hs i with hi|hi <;> norm_num [z,hi]
  simp only [moment,he,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  change (P.card : ℝ) * N.card - (N.card : ℝ) * P.card = 0
  ring

/-- Only a common sign split is required if one is free to tune the weights. -/
def commonCut (A : Matrix I J ℝ) (B : Matrix J K ℝ) (a b : ℝ) : Prop :=
  ∃ i j k l p q u v x, Frame (A i) (A j) a p u x ∧
    Frame (fun t => B t k) (fun t => B t l) b q v x ∧ Split x

omit [Fintype J] in
theorem stretch_frame {i j : I} {p : ℝ} {u x : J → ℝ}
    (hd : ∀ t, 0 < d t) (f : Frame (A i) (A j) a p u x) :
    Frame (stretch A d i) (stretch A d j) a p (fun t => u t*d t) x := by
  refine ⟨f.1,fun t => mul_pos (f.2.1 t) (hd t),f.2.2.1,?_,?_⟩
  · intro t; rw [stretch,of_apply,f.2.2.2.1]; ring
  · intro t; rw [stretch,of_apply,f.2.2.2.2]; ring

variable [Nonempty J]

theorem tune_iff (ha : Interior a) (hb : Interior b) (hA : Cap A a) (hB : Cap B b) :
    (∃ d, (∀ j, 0 < d j) ∧ Exact (mix A B d) (a*b)) ↔ commonCut A B a b := by
  constructor
  · rintro ⟨d,hd,he⟩
    obtain ⟨i,j,k,l,p,q,u,v,x,h,g,hx,_⟩ :=
      (exact_product_iff ha hb (stretch_cap hd hA) hB).mp he
    have hf := stretch_frame (fun t => inv_pos.mpr (hd t)) h
    rw [undo_scale hd] at hf
    exact ⟨i,j,k,l,p,q,_,v,x,hf,g,hx⟩
  · rintro ⟨i,j,k,l,p,q,u,v,x,f,g,hx⟩
    obtain ⟨z,hz,hm⟩ := balance_any hx
    let d := fun t => z t / (u t * v t)
    have hp (t : J) := mul_pos (f.2.1 t) (g.2.1 t)
    have hd : ∀ t, 0 < d t := fun t => div_pos (hz t) (hp t)
    refine ⟨d,hd,(exact_product_iff ha hb (stretch_cap hd hA) hB).mpr
      ⟨i,j,k,l,p,q,_,v,x,stretch_frame hd f,g,hx,?_⟩⟩
    have e : link (fun t => u t*d t) v = z := by
      funext t
      unfold link d
      rw [mul_right_comm,mul_div_cancel₀ _ (hp t).ne']
    rw [e,hm]

end Projective
