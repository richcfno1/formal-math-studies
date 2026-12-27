import Extremizers

/-! A lower bound using every rank capacity, including the short tails. -/
namespace IdealWidth
open Finset
open scoped Classical

variable {d g B : ℕ} {S : Set ℕ}

noncomputable def cells (d : ℕ) (S : Set ℕ) :=
  (cube (coords d S)).filter fun x => Normal S (expand x)

theorem cells_iff (hs : Numerical d S) (x : Vec (Fin d)) :
    x ∈ cells d S ↔ Normal S (expand x) := by
  rw [cells,mem_filter,and_iff_right_iff_imp]
  intro hi
  have h := (inclusion (closed hs (self_normal hs)) (expand_closed x)).mp (contains hi)
  rw [expand_exact] at h
  exact cube_iff.mpr h

theorem all_ideals (hs : Numerical d S) :
    {I | Normal S I}.ncard = (cells d S).card := by
  have he : {I | Normal S I} = ↑((cells d S).image expand) := by
    ext I
    rw [Set.mem_ofPred_eq,mem_coe,mem_image]
    constructor
    · intro hi
      have h := expand_inverse (closed hs hi)
      exact ⟨_,(cells_iff hs _).mpr (by rwa [h]),h⟩
    · rintro ⟨x,hx,rfl⟩
      exact (cells_iff hs _).mp hx
  rw [he,Set.ncard_coe_finset]
  exact card_image_iff.mpr fun x _ y _ he' => by
    rw [← expand_exact x,he',expand_exact]

theorem attainable_layer (hs : Numerical d S) (r : ℕ) :
    Attains S 0 (((cells d S).filter fun x => wt x = r).card) := by
  let A := (cells d S).filter fun x => wt x = r
  have hj : Set.InjOn (liftVec 0) (↑A : Set (Vec (Fin d))) :=
    fun _ _ _ _ he => funext fun i => congrFun he (some i)
  change Attains S 0 A.card
  rw [← card_image_iff.mpr hj]
  apply realize (r := r) hs
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [lift_weight,zero_add]
    exact (mem_filter.mp hx).2
  · intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact le_rfl
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (cells_iff hs x).mp (mem_filter.mp hx).1

def budget (k : Vec (Fin d)) (B : ℕ) :=
  ∑ r ∈ range (wt k+1), min B (layer k r).card

theorem capacity_bound (hs : Numerical d S) (hw : ∀ A, Admissible S 0 A → A.card ≤ B) :
    {I | Normal S I}.ncard ≤ budget (coords d S) B := by
  rw [all_ideals hs,budget]
  have ht : ∀ x ∈ cells d S, wt x ∈ range (wt (coords d S)+1) := fun _ hx =>
    mem_range.mpr (Nat.lt_succ_of_le (wt_le (cube_iff.mp (mem_filter.mp hx).1)))
  rw [← sum_card_fiberwise_eq_card_filter (cells d S) (range (wt (coords d S)+1)) wt
    |>.trans (congrArg card (filter_true_of_mem ht))]
  apply sum_le_sum
  intro r _
  obtain ⟨A,ha,he⟩ := attainable_layer hs r
  exact le_min (he ▸ hw A ha) (card_le_card (filter_subset_filter _ (filter_subset _ _)))

end IdealWidth
