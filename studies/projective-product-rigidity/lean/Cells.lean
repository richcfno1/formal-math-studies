import Reverse

/-! # Uniform bounds for the four corner products -/
namespace Projective
open Finset
variable {a b p q : ℝ} {I J K : Type} [Fintype J]
  {A : Matrix I J ℝ} {B : Matrix J K ℝ} {i j : I} {k l : K}
  {u v x y U V : J → ℝ}

omit [Fintype J] in
theorem frame_box (ha : Interior a) (h : Frame U V a p u x) :
    (∀ i, p * u i * (1-a) ≤ U i ∧ U i ≤ p * u i * (1+a)) ∧
    (∀ i, 1 * u i * (1-a) ≤ V i ∧ V i ≤ 1 * u i * (1+a)) := by
  constructor
  · intro i
    rw [h.2.2.2.1 i]
    have hp := (mul_pos h.1 (h.2.1 i)).le
    constructor <;> apply mul_le_mul_of_nonneg_left _ hp <;>
      nlinarith [(h.2.2.1 i).1,(h.2.2.1 i).2,ha.1]
  · intro i
    rw [h.2.2.2.2 i,one_mul]
    constructor <;> apply mul_le_mul_of_nonneg_left _ (h.2.1 i).le <;>
      nlinarith [(h.2.2.1 i).1,(h.2.2.1 i).2,ha.1]

theorem bound_cell (ha : Interior a) (hb : Interior b) (hp : 0 < p) (hq : 0 < q)
    (hu : ∀ t, 0 < u t) (hv : ∀ t, 0 < v t)
    (h : ∀ t, p*u t*(1-a) ≤ U t ∧ U t ≤ p*u t*(1+a))
    (g : ∀ t, q*v t*(1-b) ≤ V t ∧ V t ≤ q*v t*(1+b)) :
    p*q*((1-a)*(1-b)*mass (link u v)) ≤ ∑ t, U t * V t ∧
    ∑ t, U t * V t ≤ p*q*((1+a)*(1+b)*mass (link u v)) := by
  have h₁ (t : J) := mul_pos (mul_pos hp (hu t)) (show 0 < 1-a by linarith [ha.2])
  have h₂ (t : J) := mul_pos (mul_pos hq (hv t)) (show 0 < 1-b by linarith [hb.2])
  unfold mass link
  simp only [mul_sum]
  constructor
  · refine sum_le_sum fun t _ => ?_
    have e := mul_le_mul (h t).1 (g t).1 (h₂ t).le ((h₁ t).le.trans (h t).1)
    linarith only [e]
  · refine sum_le_sum fun t _ => ?_
    have e := mul_le_mul (h t).2 (g t).2 ((h₂ t).le.trans (g t).1)
      (((h₁ t).le.trans (h t).1).trans (h t).2)
    linarith only [e]

variable [Nonempty J]

theorem product_cells (ha : Interior a) (hb : Interior b)
    (h : Frame (A i) (A j) a p u x) (g : Frame (fun t => B t k) (fun t => B t l) b q v y) :
    let L := p*q*((1-a)*(1-b)*mass (link u v))^2
    let R := p*q*((1+a)*(1+b)*mass (link u v))^2
    L ≤ (A*B) i l * (A*B) j k ∧ L ≤ (A*B) i k * (A*B) j l ∧
    (A*B) i l * (A*B) j k ≤ R ∧ (A*B) i k * (A*B) j l ≤ R := by
  have h₁ := bound_cell ha hb h.1 one_pos h.2.1 g.2.1 (frame_box ha h).1 (frame_box hb g).2
  have h₂ := bound_cell ha hb one_pos g.1 h.2.1 g.2.1 (frame_box ha h).2 (frame_box hb g).1
  have h₃ := bound_cell ha hb h.1 g.1 h.2.1 g.2.1 (frame_box ha h).1 (frame_box hb g).1
  have h₄ := bound_cell ha hb one_pos one_pos h.2.1 g.2.1 (frame_box ha h).2 (frame_box hb g).2
  have hpos := (mul_pos (mul_pos (show 0 < 1-a by linarith [ha.2])
    (show 0 < 1-b by linarith [hb.2])) (mass_pos (link_pos h.2.1 g.2.1))).le
  have both {s t l r L R : ℝ} (hs : 0 < s) (ht : 0 < t) (hl : 0 ≤ L)
      (h₁ : s*L ≤ l ∧ l ≤ s*R) (h₂ : t*L ≤ r ∧ r ≤ t*R) :
      s*t*L^2 ≤ l*r ∧ l*r ≤ s*t*R^2 := by
    have e := mul_nonneg ht.le hl
    have f := (mul_nonneg hs.le hl).trans h₁.1
    constructor
    · linarith only [mul_le_mul h₁.1 h₂.1 e f]
    · linarith only [mul_le_mul h₁.2 h₂.2 (e.trans h₂.1) (f.trans h₁.2)]
  have e := both (mul_pos h.1 one_pos) (mul_pos one_pos g.1) hpos h₁ h₂
  have f := both (mul_pos h.1 g.1) (mul_pos one_pos one_pos) hpos h₃ h₄
  simp only [mul_one,one_mul] at e f
  exact ⟨e.1,f.1,e.2,f.2⟩

end Projective
