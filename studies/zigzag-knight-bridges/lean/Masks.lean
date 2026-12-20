import Steps

open Finset
namespace Zigzag
noncomputable section

def X (n i : ℕ) : ℤ := ((n:ℤ) - i)/2 + ↑(i%2)
def Y (n i : ℕ) : ℤ := ((n:ℤ) - i)/2 - ↑(i%2)

def select (m : ℕ) (k : ℤ) : Finset (Finset ℕ) :=
  if 0 ≤ k then powersetCard k.toNat (range m) else ∅

def C (m : ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k then m.choose k.toNat else 0

theorem sel_mem {m : ℕ} {k : ℤ} {A : Finset ℕ} :
    A ∈ select m k ↔ A ⊆ range m ∧ (A.card : ℤ) = k := by
  unfold select
  split <;> simp only [mem_powersetCard, notMem_empty, false_iff]
  · exact and_congr_right fun _ => by omega
  · rintro ⟨_,h⟩
    omega

theorem sel_card (m : ℕ) (k : ℤ) : ((select m k).card : ℝ) = C m k := by
  by_cases h : 0 ≤ k <;> simp [select,C,h]

theorem masks {n i : ℕ} (h : n%2 = i%2) :
    paths n i = signs i ×ˢ (select (a i) (X n i) ×ˢ select (b i) (Y n i)) := by
  ext p
  simp only [paths_iff,mem_product,sel_mem,a,b,X,Y]
  constructor
  · rintro ⟨hs,hm,hl,hu,hv⟩
    exact ⟨hs,⟨hm,by omega⟩,hl,by omega⟩
  · rintro ⟨hs,⟨hm,hu⟩,hl,hv⟩
    exact ⟨hs,hm,hl,by omega,by omega⟩

theorem W_count {n i : ℕ} (h : n%2 = i%2) (hi : 0 < i) :
    W n i = 2 * (C (a i) (X n i) * C (b i) (Y n i)) := by
  have hs : (signs i).card = 2 := by simp [signs,hi.ne']
  simp [W, masks h, card_product, hs, sel_card]

theorem mass_pos {n : ℕ} (hn : 5 ≤ n) : 0 < mass n := by
  let i := n - 2*(n%2)
  have hi : i ≤ n := Nat.sub_le _ _
  let p : Mask := (true,range (2*(n%2)),∅)
  have hp : p ∈ paths n i := by
    rw [paths_iff]
    simp only [p,card_range,card_empty]
    refine ⟨?_,range_mono ?_,empty_subset _,?_,?_⟩
    · simp [signs, show i ≠ 0 by unfold i; omega]
    all_goals simp only [a,b,i]; omega
  have hw : 0 < W n i := Nat.cast_pos.mpr (card_pos.mpr ⟨p,hp⟩)
  exact sum_pos' (fun j _ => W_nonneg n j) ⟨i,mem_range.mpr (by omega),hw⟩

end
end Zigzag
