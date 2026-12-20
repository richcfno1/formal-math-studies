import Merge

namespace Randic

open Finset
noncomputable section

variable {E : Graph} {e f : Edge} {x y k m : ℕ}

theorem step (x y v : ℕ) (e : Edge) :
    (if v ∈ e then 1 else 0) ≤ (if change x y v ∈ shift x y e then 1 else 0) := by
  by_cases w : v ∈ e
  · have j : change x y v ∈ shift x y e := mem_image_of_mem _ w
    simp [w,j]
  · simp [w]

theorem gain (h : Far E x y) (q : Has k m E) (hk : 2 ≤ k) (v : ℕ) :
    deg E v ≤ deg (merge x y E) (change x y v) := by
  rw [deg,deg,card_filter,merge,card_filter,sum_image (onFamily h q hk)]
  exact sum_le_sum (fun e _ => step x y v e)

theorem strictGain (h : Far E x y) (q : Has k m E) (hk : 2 ≤ k) (t : y ∈ vertices E) :
    deg E x < deg (merge x y E) (change x y x) := by
  rw [deg,deg,card_filter,merge,card_filter,sum_image (onFamily h q hk)]
  apply sum_lt_sum (fun e _ => step x y x e)
  obtain ⟨f,b,c⟩ := member.mp t
  have p : x ∉ f := h.swap.avoid b c
  have d : change x y x ∈ shift x y f := by
    exact mem_image.mpr ⟨y,c,by simp [change]⟩
  exact ⟨f,b,by simp [p,d]⟩

theorem improvement (h : Far E x y) (q : Has k m E) (hk : 2 ≤ k)
    (s : x ∈ vertices E) (t : y ∈ vertices E) :
    score E < score (merge x y E) := by
  rw [score,score,merge,sum_image (onFamily h q hk)]
  apply sum_lt_sum
  · intro e a
    apply weakPhi (good a)
    rw [product,product,shift,prod_image (onEdge h a)]
    exact prod_le_prod (fun v _ => gain h q hk v)
  obtain ⟨e,a,b⟩ := member.mp s
  refine ⟨e,a,monoPhi (good a) ?_⟩
  rw [product,product,shift,prod_image (onEdge h a)]
  exact prod_lt_prod₀ (fun _ hv => positive a hv) (fun v _ => gain h q hk v)
    ⟨x,b,strictGain h q hk t⟩

end
end Randic
