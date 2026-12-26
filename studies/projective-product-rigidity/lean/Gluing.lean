import RankTwo

/-! # Gluing two independently extremal neighboring products -/
namespace Projective
open Finset Matrix
variable {H I J K : Type} {b p q : ℝ}
    {B : Matrix I J ℝ} {w x : I → ℝ} {z y : J → ℝ} {k l : J} {i j : I}

theorem compatible_scales (hb : Interior b)
    (g : Frame (fun t => B t k) (fun t => B t l) b q w x)
    (f : Frame (B i) (B j) b p z y) (hi : x i = 1) (hj : x j = -1) :
    p*w j = w i := by
  have hp : 0 < 1+b := by linarith [hb.1]
  have hn : 0 < 1-b := by linarith [hb.2]
  have h₁ : ∀ r, B r k = q*w r*(1+b*x r) := g.2.2.2.1
  have h₂ : ∀ r, B r l = w r*(1-b*x r) := g.2.2.2.2
  obtain ⟨h₃,h₄⟩ := frame_box hb f
  have e₁ := (h₃ k).2
  have e₂ := (h₄ k).1
  have e₃ := (h₃ l).1
  have e₄ := (h₄ l).2
  rw [h₁,hi,mul_one] at e₁
  rw [h₁,hj,mul_neg_one,← sub_eq_add_neg,one_mul] at e₂
  rw [h₂,hi,mul_one] at e₃
  rw [h₂,hj,mul_neg_one,sub_neg_eq_add,one_mul] at e₄
  apply le_antisymm
  · exact (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right e₄ hp) f.1.le).trans
      (le_of_mul_le_mul_right e₃ hn)
  · apply le_of_mul_le_mul_left _ g.1
    exact (le_of_mul_le_mul_right e₁ hp).trans (by
      rw [mul_left_comm q]
      exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right e₂ hn) f.1.le)

theorem flip_frame {U V : J → ℝ} (h : Frame U V b p z y) :
    Frame V U b p⁻¹ (fun t => p*z t) (fun t => -y t) := by
  refine ⟨inv_pos.mpr h.1,fun t => mul_pos h.1 (h.2.1 t),?_,?_,?_⟩
  · intro t
    constructor <;> linarith [(h.2.2.1 t).1,(h.2.2.1 t).2]
  · intro t
    rw [h.2.2.2.2 t,inv_mul_cancel_left₀ h.1.ne']
    ring
  · intro t
    rw [h.2.2.2.1 t]
    ring

theorem flip_split (hy : Split y) : Split (fun t => -y t) := by
  simpa using orient (ε := -1) (Or.inr rfl) hy

variable [Fintype J]

theorem flip_balance {v : J → ℝ} (hm : moment (link z v) y = 0) (p q : ℝ) :
    moment (link (fun t => p*z t) (fun t => q*v t)) (fun t => -y t) = 0 := by
  calc
    _ = -(p*q) * moment (link z v) y := by
      unfold moment link
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by ring
    _ = _ := by rw [hm,mul_zero]

theorem aligned_shape (hb : Interior b) (hr : B.rank ≤ 2)
    (g : Frame (fun t => B t k) (fun t => B t l) b q w x) (hx : Split x)
    (f : Frame (B i) (B j) b p z y) (hi : x i = 1) (hj : x j = -1)
    (m : I) (t : J) :
    B m t = w m*(z t/w j)*(1+b*x m*y t) := by
  have e := compatible_scales hb g f hi hj
  have hw := g.2.1 j
  rcases hx.1 m with hm|hm
  · have h := same_rows hb hr g hx (hm.trans hi.symm) t
    rw [f.2.2.2.1 t, ← e] at h
    rw [hm]
    field_simp
    apply mul_left_cancel₀ f.1.ne'
    linarith only [h]
  · have h := same_rows hb hr g hx (hm.trans hj.symm) t
    rw [f.2.2.2.2 t] at h
    rw [hm]
    field_simp
    linarith only [h]

variable [Fintype I] {A : Matrix H I ℝ} {C : Matrix J K ℝ} {a c d : ℝ}
    {u : I → ℝ} {v : J → ℝ} {m n : H} {r s : K}

theorem glue_oriented (hb : Interior b) (hr : B.rank ≤ 2)
    (h : Frame (A m) (A n) a d u x)
    (g : Frame (fun t => B t k) (fun t => B t l) b q w x)
    (hx : Split x) (hm : moment (link u w) x = 0)
    (f : Frame (B i) (B j) b p z y)
    {d' : ℝ} (e : Frame (fun t => C t r) (fun t => C t s) c d' v y)
    (hy : Split y) (hn : moment (link z v) y = 0)
    (hi : x i = 1) (hj : x j = -1) : Coherent A B C a b c := by
  refine ⟨m,n,r,s,d,d',u,v,w,fun t => z t / w j,x,y,h,e,hx,hy,g.2.1,
    fun t => div_pos (f.2.1 t) (g.2.1 j),aligned_shape hb hr g hx f hi hj,hm,?_⟩
  simp only [moment,link,div_mul_eq_mul_div,← Finset.sum_div]
  change moment (link z v) y / w j = 0
  rw [hn,zero_div]

variable [Nonempty I] [Nonempty J]

theorem glue (ha : Interior a) (hb : Interior b) (hc : Interior c)
    (hA : Cap A a) (hB : Cap B b) (hC : Cap C c)
    (hL : Exact (A*B) (a*b)) (hr : B.rank ≤ 2) (hR : Exact (B*C) (b*c)) :
    Coherent A B C a b c := by
  obtain ⟨m,n,k,l,d,q,u,w,x,h,g,hx,hm⟩ := (exact_product_iff ha hb hA hB).mp hL
  obtain ⟨i,j,r,s,p,d',z,v,y,f,e,hy,hn⟩ := (exact_product_iff hb hc hB hC).mp hR
  have hne := opposite_labels hb hr g hx f hy
  rcases hx.1 i with hi|hi
  · have hj := (hx.1 j).resolve_left fun he => hne (hi.trans he.symm)
    exact glue_oriented hb hr h g hx hm f e hy hn hi hj
  · have hj := (hx.1 j).resolve_right fun he => hne (hi.trans he.symm)
    exact glue_oriented hb hr h g hx hm (flip_frame f) (flip_frame e)
      (flip_split hy) (flip_balance hn p d') hj hi

end Projective
