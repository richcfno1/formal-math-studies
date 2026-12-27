import Incidence

noncomputable section
namespace Pinned
open Module LinearMap
variable {I F : Type*} [Field F] [Fintype I] [PartialOrder I]
variable {A B Z : Matrix I I F} {a b : I → F} {i j : I}

open scoped Classical

def position (i : I) := (Finset.univ.filter (fun k => k ≤ i)).card
def gap (i j : I) := position j - position i

theorem position_strict (h : i < j) : position i < position j := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff.mpr
  refine ⟨j,by simp [h.not_ge],?_⟩
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl|hg
  · simp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hg).2).trans h.le⟩

theorem gap_pos (h : i < j) : 0 < gap i j := Nat.sub_pos_of_lt (position_strict h)

theorem gaps {k : I} (h₁ : i < k) (h₂ : k < j) :
    gap i k < gap i j ∧ gap k j < gap i j := by
  have := position_strict h₁
  have := position_strict h₂
  unfold gap
  omega

def interior (i j : I) := Finset.univ.filter (fun k => i < k ∧ k < j)
def rest (A B : Matrix I I F) (i j : I) := ∑ k ∈ interior i j, A i k * B k j

theorem product_entry (ha : Diag a A) (hb : Diag b B) (h : i < j) :
    (A*B) i j = a i * B i j + (A i j * b j + rest A B i j) := by
  have hs : insert i (insert j (interior i j)) ⊆ Finset.univ := Finset.subset_univ _
  rw [Matrix.mul_apply,← Finset.sum_subset hs]
  · rw [Finset.sum_insert (by simp [interior,h.ne]), Finset.sum_insert (by simp [interior]),
      ha.2,hb.2]
    rfl
  intro k _ hk
  apply on_edge _ _ ha.1 hb.1
  rintro ⟨hl,hr⟩
  apply hk
  rcases hl.eq_or_lt with rfl|h1
  · simp
  rcases hr.eq_or_lt with rfl|h2
  · simp
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2⟩))

theorem comm_entry (ha : Diag a A) (hb : Diag b B) (h : i < j) :
    (A*B-B*A) i j = Z i j ↔
    (a i-a j)*B i j - (b i-b j)*A i j = Z i j - rest A B i j + rest B A i j := by
  rw [Matrix.sub_apply,product_entry ha hb h,product_entry hb ha h]
  have h0 : (a i-a j)*B i j - (b i-b j)*A i j =
      a i * B i j + (A i j * b j + rest A B i j) -
      (b i * A i j + (B i j * a j + rest B A i j)) - rest A B i j + rest B A i j := by ring
  rw [h0,add_left_inj,sub_left_inj]

def Reads (A B : Matrix I I F) (n : ℕ) : Prop :=
  ∀ i j, i < j → gap i j ≤ n → A i j = B i j

theorem rest_eq {A' B' : Matrix I I F} {n : ℕ} (ha : Reads A A' n) (hb : Reads B B' n)
    (h : gap i j ≤ n+1) : rest A B i j = rest A' B' i j := by
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hk).2
  have := gaps h1 h2
  rw [ha i k h1 (by omega),hb k j h2 (by omega)]

def FreeAt (a : I → F) (A B : Matrix I I F) (i j : I) :=
  if a i = a j then B i j else A i j

omit [Fintype I] [PartialOrder I] in
theorem scalar_solve (x y r t : F) (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ u v, x*v-y*u = r ∧ (if x = 0 then v else u) = t := by
  by_cases h₀ : x = 0
  · have hy := h.resolve_left (not_not.mpr h₀)
    exact ⟨-r/y,t,by rw [h₀]; field_simp; ring,by simp [h₀]⟩
  exact ⟨t,(r+y*t)/x,by field_simp; ring,by simp [h₀]⟩

omit [Fintype I] [PartialOrder I] in
theorem scalar_unique {x y r t u v w z : F} (h : x ≠ 0 ∨ y ≠ 0)
    (he : x*v-y*u = r) (hg : x*z-y*w = r)
    (h₁ : (if x = 0 then v else u) = t) (h₂ : (if x = 0 then z else w) = t) :
    u = w ∧ v = z := by
  by_cases h₀ : x = 0
  · have hy := h.resolve_left (not_not.mpr h₀)
    simp only [h₀,ite_true] at h₁ h₂
    exact ⟨mul_left_cancel₀ hy (by rw [h₀] at he hg; simpa using he.trans hg.symm),h₁.trans h₂.symm⟩
  simp only [h₀,ite_false] at h₁ h₂
  exact ⟨h₁.trans h₂.symm,mul_left_cancel₀ h₀ (by rw [h₁] at he; rw [h₂] at hg; exact sub_left_inj.mp (he.trans hg.symm))⟩

end Pinned
