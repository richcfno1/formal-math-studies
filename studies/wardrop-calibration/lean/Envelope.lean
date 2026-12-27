import Modes

/-!
# A finite family of powers

A supporting multiplier can be chosen at the boundary or where
two active minimizing arguments lie on opposite sides of one.
-/

open Set
noncomputable section
namespace Wardrop
variable {I : Type*} {d : I → ℕ} {θ : I → ℝ} {β p : ℝ}

def Catalog (d : I → ℕ) (θ : I → ℝ) : Prop :=
  (∀ i, 0 < θ i) ∧ (∀ i, d i = 0 → θ i ≤ 1) ∧ ∃ i, d i = 0 ∧ θ i = 1

def Supports (d : I → ℕ) (θ : I → ℝ) (p β : ℝ) : Prop :=
  0 < p ∧ p ≤ 1 ∧ ∀ i, β ≤ dual (d i) (p*θ i)

def Active (d : I → ℕ) (θ : I → ℝ) (p β : ℝ) (i : I) : Prop :=
  dual (d i) (p*θ i) = β

def Bracket (d : I → ℕ) (θ : I → ℝ) (p β : ℝ) : Prop :=
  (∃ i, Active d θ p β i ∧ touch (d i) (p*θ i) ≤ 1) ∧
    (p = 1 ∨ ∃ j, Active d θ p β j ∧ 1 ≤ touch (d j) (p*θ j))

theorem cap (hc : Catalog d θ) (hs : Supports d θ p β) : β ≤ p := by
  obtain ⟨i,hd,hθ⟩ := hc.2.2
  simpa [hd,hθ,dual_const] using hs.2.2 i

theorem support_line (hc : Catalog d θ) (hs : Supports d θ p β) (i : I)
    {z : ℝ} (hz : 0 ≤ z) : β ≤ line (d i) (p*θ i) z :=
  (hs.2.2 i).trans (dual_le (mul_pos hs.1 (hc.1 i)).le (fun h =>
    (mul_le_of_le_one_left (hc.1 i).le hs.2.1).trans (hc.2.1 i h)) hz)

theorem active_strict (hc : Catalog d θ) (hs : Supports d θ p β)
    {i : I} (hi : Active d θ p β i) (hp : p < 1) : touch (d i) (p*θ i) ≠ 1 := by
  intro h
  simp [Active,dual,line,h] at hi
  exact hp.not_ge (hi.trans_le (cap hc hs))

section Finite
variable [Fintype I]

def lowest (f : I → ℝ → ℝ) (i : I) : Set ℝ :=
  ⋂ j, {p | f i p ≤ f j p}

omit [Fintype I] in
theorem lowest_closed {f : I → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) (i : I) :
    IsClosed (lowest f i) :=
  isClosed_iInter fun j => isClosed_le (hf i) (hf j)

theorem lowest_exists [Nonempty I] (f : I → ℝ → ℝ) (p : ℝ) :
    ∃ i, p ∈ lowest f i := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun j => f j p) Finset.univ_nonempty
  exact ⟨i,mem_iInter.mpr (fun j => hi j (Finset.mem_univ j))⟩

theorem cross_lower [Nonempty I] {f z : I → ℝ → ℝ} (hf : ∀ i, Continuous (f i))
    (hz : ∀ i, Continuous (z i)) (h0 : ∀ i, z i 0 < 1) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      (∃ i, p ∈ lowest f i ∧ z i p ≤ 1) ∧
      (p = 1 ∨ ∃ j, p ∈ lowest f j ∧ 1 ≤ z j p) := by
  let L := ⋃ i, lowest f i ∩ {p | z i p ≤ 1}
  let H := ⋃ i, lowest f i ∩ {p | 1 ≤ z i p}
  have hL : IsClosed L :=
    isClosed_iUnion_of_finite fun i =>
      (lowest_closed hf i).inter (isClosed_le (hz i) continuous_const)
  have hH : IsClosed H :=
    isClosed_iUnion_of_finite fun i =>
      (lowest_closed hf i).inter (isClosed_le continuous_const (hz i))
  have hu : Icc (0:ℝ) 1 ⊆ L ∪ H := by
    intro x _
    obtain ⟨i,hi⟩ := lowest_exists f x
    rcases le_total (z i x) 1 with h|h
    · exact Or.inl (mem_iUnion.mpr ⟨i,hi,h⟩)
    exact Or.inr (mem_iUnion.mpr ⟨i,hi,h⟩)
  by_cases h : (1:ℝ) ∈ L
  · exact ⟨1,one_pos,le_rfl,mem_iUnion.mp h,Or.inl rfl⟩
  obtain ⟨i,hi⟩ := lowest_exists f 0
  have hlo : (0:ℝ) ∈ L := mem_iUnion.mpr ⟨i,hi,(h0 i).le⟩
  have hhi : (1:ℝ) ∈ H := (hu (right_mem_Icc.mpr zero_le_one)).resolve_left h
  obtain ⟨p,hp,hl,hu'⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc L H hL hH hu
    ⟨0,left_mem_Icc.mpr zero_le_one,hlo⟩ ⟨1,right_mem_Icc.mpr zero_le_one,hhi⟩
  obtain ⟨j,hj,hj'⟩ := mem_iUnion.mp hu'
  have hp' : 0 < p := hp.1.lt_of_ne (by
    rintro rfl
    exact (h0 j).not_ge hj')
  exact ⟨p,hp',hp.2,mem_iUnion.mp hl,Or.inr ⟨j,hj,hj'⟩⟩

theorem bracket_exists (hc : Catalog d θ) :
    ∃ p β : ℝ, Supports d θ p β ∧ Bracket d θ p β ∧ 0 < β := by
  obtain ⟨k,_⟩ := hc.2.2
  have : Nonempty I := ⟨k⟩
  let f i (p : ℝ) := dual (d i) (p*θ i)
  let z i (p : ℝ) := touch (d i) (p*θ i)
  have hf (i : I) : Continuous (f i) := (dual_cont _).comp (continuous_id.mul continuous_const)
  have hz (i : I) : Continuous (z i) := (touch_cont _).comp (continuous_id.mul continuous_const)
  obtain ⟨p,hp,hp',⟨i,hi,hi'⟩,h⟩ := cross_lower hf hz (by simp [z,touch_zero])
  have hmin (j) : f i p ≤ f j p := mem_iInter.mp hi j
  refine ⟨p,f i p,⟨hp,hp',hmin⟩,⟨⟨i,rfl,hi'⟩,?_⟩,
    dual_positive (mul_pos hp (hc.1 i)) hi'⟩
  rcases h with h|⟨j,hj,hj'⟩
  · exact Or.inl h
  exact Or.inr ⟨j,le_antisymm (mem_iInter.mp hj i) (hmin j),hj'⟩

end Finite
end Wardrop
