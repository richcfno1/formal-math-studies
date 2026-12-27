import Corners

/-! # The inverse theorem for three rectangular factors -/
namespace Projective
open Finset
variable {H I J K : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {A : Matrix H I ℝ} {B : Matrix I J ℝ} {C : Matrix J K ℝ}
  {a b c p q : ℝ} {r s : K} {u w x : I → ℝ} {v z y : J → ℝ}

omit [Fintype I] [Nonempty I] in
theorem middle_shape (hb : Interior b) (hc : Interior c) (hB : Cap B b)
    (h : Frame (fun t => (B*C) t r) (fun t => (B*C) t s) (b*c) p w x)
    (g : Frame (fun t => C t r) (fun t => C t s) c q v y) (hs : Split x) :
    ∃ z, (∀ t, 0 < z t) ∧ Split y ∧ moment (link z v) y = 0 ∧
      ∀ i j, B i j = w i*z j*(1+b*x i*y j) := by
  obtain ⟨hx,⟨i,hi⟩,⟨j,hj⟩⟩ := hs
  obtain ⟨hy,z,hz,hm,h₁,h₂⟩ := opposite_rows hb hc hB h g hi hj
  refine ⟨z,hz,balanced_split (link_pos hz g.2.1) hy hm,hm,?_⟩
  intro l t
  have hp := box_step hb (sign_box hy t)
  rcases hx l with hl|hl
  · obtain ⟨_,z',_,_,h₃,h₄⟩ := opposite_rows hb hc hB h g hl hj
    have e : z' t = z t := mul_left_cancel₀ (h.2.1 j).ne'
      (mul_right_cancel₀ hp.2.ne' ((h₄ t).symm.trans (h₂ t)))
    rw [h₃ t,e,hl,mul_one]
  · obtain ⟨_,z',_,_,h₃,h₄⟩ := opposite_rows hb hc hB h g hi hl
    have e : z' t = z t := mul_left_cancel₀ (h.2.1 i).ne'
      (mul_right_cancel₀ hp.1.ne' ((h₃ t).symm.trans (h₁ t)))
    rw [h₄ t,e,hl]
    ring

omit [Nonempty J] in
theorem sign_sum (hy : Signs y) (hm : moment z y = 0) (a b p q : ℝ) :
    ∑ i, p*z i*(1+a*y i)*(q*(1+b*y i)) = p*q*mass z*(1+a*b) := by
  have e (i : J) : p*z i*(1+a*y i)*(q*(1+b*y i)) =
      p*q*(1+a*b)*z i + p*q*(a+b)*(z i*y i) := by
    rcases hy i with hi|hi <;> rw [hi] <;> ring
  simp_rw [e, sum_add_distrib, ← Finset.mul_sum]
  change p*q*(1+a*b)*mass z + p*q*(a+b)*moment z y = _
  rw [hm]
  ring

omit [Fintype I] [Nonempty I] in
theorem pass_frame
    (hw : ∀ i, 0 < w i) (hz : ∀ t, 0 < z t) (hx : Signs x) (hy : Signs y)
    (h : ∀ i j, B i j = w i*z j*(1+b*x i*y j))
    (g : Frame (fun t => C t r) (fun t => C t s) c q v y) (hm : moment (link z v) y = 0) :
    Frame (fun t => (B*C) t r) (fun t => (B*C) t s) (b*c) q
      (fun i => w i * mass (link z v)) x := by
  have hT := mass_pos (link_pos hz g.2.1)
  refine ⟨g.1,fun i => mul_pos (hw i) hT,sign_box hx,?_,?_⟩
  · intro i
    simp only [Matrix.mul_apply]
    calc
      _ = ∑ j, w i*link z v j*(1+b*x i*y j)*(q*(1+c*y j)) := by
        refine sum_congr rfl fun j _ => ?_
        have e : C j r = q*v j*(1+c*y j) := g.2.2.2.1 j
        rw [h,e,link]; ring
      _ = _ := by rw [sign_sum hy hm]; ring
  · intro i
    simp only [Matrix.mul_apply]
    calc
      _ = ∑ j, w i*link z v j*(1+b*x i*y j)*(1*(1+(-c)*y j)) := by
        refine sum_congr rfl fun j _ => ?_
        have e : C j s = v j*(1-c*y j) := g.2.2.2.2 j
        rw [h,e,link]; ring
      _ = _ := by rw [sign_sum hy hm]; ring

/-- Both outer pairs select two cuts. The entire middle matrix must respect them,
with independent balance constraints at the two internal boundaries. -/
def Coherent (A : Matrix H I ℝ) (B : Matrix I J ℝ) (C : Matrix J K ℝ) (a b c : ℝ) : Prop :=
  ∃ i j r s p q u v w z x y,
    Frame (A i) (A j) a p u x ∧ Frame (fun t => C t r) (fun t => C t s) c q v y ∧
    Split x ∧ Split y ∧ (∀ t, 0 < w t) ∧ (∀ t, 0 < z t) ∧
    (∀ i j, B i j = w i*z j*(1+b*x i*y j)) ∧
    moment (link u w) x = 0 ∧ moment (link z v) y = 0

theorem exact_triple_iff (ha : Interior a) (hb : Interior b) (hc : Interior c)
    (hA : Cap A a) (hB : Cap B b) (hC : Cap C c) :
    Exact (A*(B*C)) (a*(b*c)) ↔ Coherent A B C a b c := by
  rw [exact_product_iff ha (interior_mul hb hc) hA (product_cap hb hc hB hC)]
  constructor
  · rintro ⟨i,j,r,s,p,d,u,w,x,h,f,hx,hm⟩
    obtain ⟨q,v,y,g⟩ := frame_cols hC hc r s
    obtain ⟨z,hz,hy,hn,he⟩ := middle_shape hb hc hB f g hx
    exact ⟨i,j,r,s,p,q,u,v,w,z,x,y,h,g,hx,hy,f.2.1,hz,he,hm,hn⟩
  · rintro ⟨i,j,r,s,p,q,u,v,w,z,x,y,h,g,hx,hy,hw,hz,he,hm,hn⟩
    refine ⟨i,j,r,s,p,q,u,_,x,h,pass_frame hw hz hx.1 hy.1 he g hn,hx,?_⟩
    calc
      _ = moment (link u w) x * mass (link z v) := by
        unfold moment link
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hm,zero_mul]

end Projective
