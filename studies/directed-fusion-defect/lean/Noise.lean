import Uncertain

noncomputable section
namespace Fusion
variable {ι : Type*}

structure Noise (ι : Type*) where
  e : ι → ℝ
  pos : ∀ i, 0 ≤ e i

namespace Noise

variable (E : Noise ι) (B : Band ι) (M : Mass ι) (i j : ι)

def near (x y : ι → ℝ) := ∀ k, |y k - x k| ≤ E.e k

theorem same (x : ι → ℝ) : E.near x x := fun k => by simpa using E.pos k

open Classical in
theorem tie {y : ι → ℝ} (hne : i ≠ j) (h : y i - y j = E.e i + E.e j) :
    ∃ x, E.near x y ∧ x i = x j := by
  let x : ι → ℝ := fun k => if k = i then y k - E.e k
    else if k = j then y k + E.e k else y k
  refine ⟨x,fun k => ?_,by simp [x,hne.symm]; linarith⟩
  by_cases ha : k = i
  · subst k
    simp [x,abs_of_nonneg (E.pos i)]
  by_cases hb : k = j
  · subst k
    simp [x,hne.symm,abs_of_nonneg (E.pos j)]
  simpa [x,ha,hb] using E.pos k

variable [Fintype ι]

def radius := max (E.e i + E.e j - margin M (B.hostile i j) i j) 0

theorem upper {H : Graph ι} {x y : ι → ℝ} (hne : i ≠ j) (hg : B.admits H)
    (h : E.near x y) (hx : x i ≤ x j) : jump M H i j y ≤ E.radius B M i j := by
  refine (envelope_le M H i j y).trans (max_le_max (sub_le_sub ?_ (B.worst i j M hne hg)) le_rfl)
  linarith only [hx,(abs_le.mp (h i)).2,(abs_le.mp (h j)).1]

theorem attain (hne : i ≠ j) :
    ∃ x y, E.near x y ∧ x i = x j ∧
      jump M (B.hostile i j) i j y = E.radius B M i j := by
  obtain ⟨y,h,he⟩ := (envelope M (B.hostile i j) i j hne (E.e i + E.e j)).1
  obtain ⟨x,hx,ht⟩ := E.tie i j hne h
  exact ⟨x,y,hx,ht,he⟩

theorem sharp (hne : i ≠ j) :
    IsGreatest {v | ∃ H x y, B.admits H ∧ E.near x y ∧ x i ≤ x j ∧ jump M H i j y = v}
      (E.radius B M i j) := by
  obtain ⟨x,y,hx,ht,he⟩ := E.attain B M i j hne
  refine ⟨⟨_,x,y,B.member i j,hx,ht.le,he⟩,?_⟩
  rintro _ ⟨H,v,w,hg,hn,h,rfl⟩
  exact E.upper B M i j hne hg hn h
end Noise

end Fusion
