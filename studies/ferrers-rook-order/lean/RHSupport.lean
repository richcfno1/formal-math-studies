import RHChart

/-!
# Exact support by two reversed blocks
-/

namespace Rook
open Finset Equiv
noncomputable section
variable {n h : ℕ} {b : Board n}

def Reach (b : Board n) (h : ℕ) := ∃ σ : Assignment n, hits b σ = h

def Fits (M : Multiset ℤ) (n h : ℕ) :=
  h ≤ n ∧ ∀ x ∈ M, x ≤ (h:ℤ) ∧ (h:ℤ) < n + x

theorem upper_count (h : ℕ) (hh : h ≤ n) :
    (∑ i : Fin n, if n ≤ h+i.val then 1 else 0) = h := by
  by_cases hz : h = 0
  · exact (sum_eq_zero (fun i _ => ite_eq_right (by omega))).trans hz.symm
  let p : Fin n := ⟨n-h,by omega⟩
  have he : (univ.filter fun i : Fin n => n ≤ h+i.val) = Ici p := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_Ici,Fin.le_def,p]
    omega
  rw [sum_boole, he, Fin.card_Ici]
  simp only [Nat.cast_id,p]
  omega

theorem reach_fits (hb : Ferrers b) (hr : Reach b h) : Fits (roots b) n h := by
  obtain ⟨σ,rfl⟩ := hr
  refine ⟨hit_bound _ _,fun x hx => ?_⟩
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
  let f (j : Fin n) : ℕ := if n ≤ b i + (σ j).val then 1 else 0
  have hf : ∑ j, f j = b i :=
    (Equiv.sum_comp σ (fun z => if n ≤ b i + z.val then 1 else 0)).trans
      (upper_count _ (hb.2 i))
  have hl : b i ≤ hits b σ + i.val := by
    rw [← hf, hits, ← Fin.card_Iio i,
      ← filter_univ_mem (Iio i), card_filter, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    simp only [mem_Iio]
    by_cases ht : j < i
    · rw [ite_eq_left ht]
      unfold f
      split <;> omega
    have := hb.1 (le_of_not_gt ht)
    unfold f cell
    split <;> split <;> omega
  have hu : hits b σ ≤ b i + (n-1-i.val) := by
    rw [← hf, hits, ← Fin.card_Ioi i,
      ← filter_univ_mem (Ioi i), card_filter, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    simp only [mem_Ioi]
    by_cases ht : i < j
    · rw [ite_eq_left ht]
      unfold cell
      split <;> omega
    have := hb.1 (le_of_not_gt ht)
    unfold f cell
    split <;> split <;> omega
  unfold root
  omega

def twoRev (h : ℕ) (i : Fin n) : Fin n :=
  if _ : i.val < n-h then ⟨n-h-1-i.val,by omega⟩
  else ⟨n+(n-h)-1-i.val,by omega⟩

theorem twoRev_twice (h : ℕ) (i : Fin n) : twoRev h (twoRev h i) = i := by
  apply Fin.ext
  have e (j : Fin n) : (twoRev h j).val = if j.val < n-h then n-h-1-j.val
      else n+(n-h)-1-j.val := by unfold twoRev; split <;> rfl
  rw [e,e]
  split <;> split <;> omega

theorem fits_reach (hf : Fits (roots b) n h) : Reach b h := by
  let σ : Assignment n := ⟨twoRev h, twoRev h, twoRev_twice h, twoRev_twice h⟩
  refine ⟨σ,?_⟩
  rw [hits]
  refine Eq.trans ?_ (upper_count h hf.1)
  refine sum_congr rfl fun i _ => ?_
  have he := hf.2 (root b i) (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  unfold root at he
  change (if n ≤ b i + (twoRev h i).val then 1 else 0) = _
  unfold twoRev
  split <;> split <;> split <;> simp only at * <;> omega

theorem support (hb : Ferrers b) : Reach b h ↔ Fits (roots b) n h :=
  ⟨reach_fits hb,fits_reach⟩

end
end Rook
