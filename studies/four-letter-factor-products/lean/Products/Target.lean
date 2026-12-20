import Products.Source
import Products.LargeSync
import Products.LargeTables

namespace Products
open Data Finite

private def check (a b : Nat) : Prop :=
  ∀ x y : Seven, x ≠ y →
    (List.range (a+1)).any (fun i => psi x i != psi y i) = true ∧
    (List.range (76-b)).any (fun i => psi x (b+i) != psi y (b+i)) = true ∧
    (List.range (b+1-a)).any (fun i => psi x (a+i) != psi y (a+i)) = true

private instance (a b : Nat) : Decidable (check a b) := by unfold check; infer_instance

private theorem good (a b : Nat) (ha : a ≤ b) (hb : b < 76) (hc : check a b) :
    Marker psi 76 a b := by
  refine ⟨ha,hb,?_,?_,?_⟩
  · intro x y h
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi,ne⟩ := List.any_eq_true.mp (hc x y hn).1
    rw [List.mem_range] at hi
    simp [h i (by omega)] at ne
  · intro x y h
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi,ne⟩ := List.any_eq_true.mp (hc x y hn).2.1
    rw [List.mem_range] at hi
    simp [h (b+i) (by omega) (by omega)] at ne
  · intro x y h
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi,ne⟩ := List.any_eq_true.mp (hc x y hn).2.2
    rw [List.mem_range] at hi
    simp [h (a+i) (by omega) (by omega)] at ne

/-- Three interior intervals suffice, irrespective of the initial phase. -/
theorem locate (x : Nat) :
    ∃ r ≤ 36, Marker psi 76 ((x+r)%76) (((x+r)%76)+2) := by
  let y := x%76
  by_cases h : y ≤ 16
  · refine ⟨16-y,by omega,?_⟩
    rw [show (x+(16-y))%76 = 16 by omega]
    exact good _ _ (by decide) (by decide) (by decide +kernel)
  by_cases h' : y ≤ 32
  · refine ⟨32-y,by omega,?_⟩
    rw [show (x+(32-y))%76 = 32 by omega]
    exact good _ _ (by decide) (by decide) (by decide +kernel)
  by_cases h'' : y ≤ 58
  · refine ⟨58-y,by omega,?_⟩
    rw [show (x+(58-y))%76 = 58 by omega]
    exact good _ _ (by decide) (by decide) (by decide +kernel)
  · refine ⟨92-y,by omega,?_⟩
    rw [show (x+(92-y))%76 = 16 by omega]
    exact good _ _ (by decide) (by decide) (by decide +kernel)

/-- The four-letter witness admits no run of floor(p/2)+1 consecutive edges. -/
theorem targetBound (p : Nat) (hp : 0 < p) (s : Chain target p (p/2)) : False := by
  by_cases sm : p ≤ 57
  · exact excluded coverLarge (by decide) hp (by omega) (largeValid p hp sm) s
  have syn := syncOfCheck coverLarge (by decide) (by decide) (by decide) largeSyn
  have mult := s.aligned syn (by decide) (by omega) (by omega) (by omega)
  let t := p/76
  have e : p = t*76 := by omega
  have a : Chain (image source psi 76) (t*76) (p/2) := by rw [← e]; exact s
  obtain ⟨r,hr,hmark⟩ := locate (a.atPos 0)
  apply sourceBound t (by omega)
  exact a.decode syn (by omega) hmark r _ (by omega) (by omega) rfl

end Products
