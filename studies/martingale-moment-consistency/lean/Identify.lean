import Range

noncomputable section
open Finset
namespace MomentPath

def weight (p : Law) (a : ℝ) := p (fun x => if |x| = a then 1 else 0)

def Radii (p : Law) (S : Finset ℝ) : Prop :=
  ∀ f g, (∀ x, |x| ∈ S → f x = g x) → p f = p g

variable {p q : Law} {S : Finset ℝ}

theorem radii_both (hp : Dist p) (hq : Dist q) :
    ∃ S, Radii p S ∧ Radii q S ∧ 0 ∈ S ∧ ∀ a ∈ S, 0 ≤ a := by
  obtain ⟨U,u⟩ := hp.finite
  obtain ⟨V,v⟩ := hq.finite
  refine ⟨insert 0 ((U ∪ V).image abs), ?_,?_,by simp,?_⟩
  · exact fun f g h => u f g fun x hx => h x (mem_insert_of_mem
      (mem_image_of_mem abs (mem_union.mpr (Or.inl hx))))
  · exact fun f g h => v f g fun x hx => h x (mem_insert_of_mem
      (mem_image_of_mem abs (mem_union.mpr (Or.inr hx))))
  intro a ha
  rcases mem_insert.mp ha with h|h
  · exact h.ge
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact abs_nonneg x

theorem magnitude_sum (r : Radii p S) (f : ℝ → ℝ) :
    p (fun x => f |x|) = ∑ a ∈ S, f a * weight p a := by
  let g : ℝ → ℝ → ℝ := fun a x => f a * (if |x| = a then 1 else 0)
  calc
    _ = p (∑ a ∈ S, g a) := by
      apply r
      intro x hx
      simp [Finset.sum_apply, g, hx]
    _ = _ := by
      rw [map_sum]
      exact sum_congr rfl fun a _ => scale p (f a) (fun x => if |x| = a then 1 else 0)

theorem radius_gap (s : Finset ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ t, 0 ≤ t ∧ t < a ∧ ∀ x ∈ s, x < a → x ≤ t := by
  let u := insert 0 (s.filter fun x => x < a)
  have z : (0 : ℝ) ∈ u := mem_insert_self _ _
  obtain ⟨t,ht,h⟩ := u.exists_max_image id ⟨_,z⟩
  refine ⟨t,h _ z,?_,fun x hx l => h x (mem_insert_of_mem (mem_filter.mpr ⟨hx,l⟩))⟩
  rcases mem_insert.mp ht with e|e
  · rwa [e]
  exact (mem_filter.mp e).2

theorem positive_identified (r : Radii p S) (u : Radii q S)
    (e : ∀ t, 0 ≤ t → p (hinge t) = q (hinge t)) :
    ∀ a ∈ S, 0 < a → weight p a = weight q a := by
  by_contra! h
  obtain ⟨a,ha,l,d⟩ := h
  let bad := S.filter fun x => 0 < x ∧ weight p x ≠ weight q x
  have b : a ∈ bad := mem_filter.mpr ⟨ha,l,d⟩
  obtain ⟨x,hx,m⟩ := bad.exists_max_image id ⟨a,b⟩
  obtain ⟨xs,xp,xn⟩ := mem_filter.mp hx
  obtain ⟨t,t0,tx,z⟩ := radius_gap S xp
  let f (a : ℝ) := max (a - t) 0 ^ 2
  have w := (magnitude_sum r f).symm.trans ((e t t0).trans (magnitude_sum u f))
  have y := sub_eq_zero.mpr w
  rw [← sum_sub_distrib, sum_eq_single_of_mem x xs] at y
  · have g : 0 < f x := sq_pos_of_pos (lt_of_lt_of_le (sub_pos.mpr tx) (le_max_left _ _))
    exact xn (mul_left_cancel₀ g.ne' (sub_eq_zero.mp y))
  intro j js jx
  rcases lt_or_gt_of_ne jx with l|l
  · simp [f, max_eq_right (sub_nonpos.mpr (z j js l))]
  have g : weight p j = weight q j := by
    by_contra neq
    exact l.not_ge (m j (mem_filter.mpr ⟨js,xp.trans l,neq⟩))
  rw [g, sub_self]

end MomentPath
