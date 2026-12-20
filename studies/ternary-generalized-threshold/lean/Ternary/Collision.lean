import Ternary.Rows

namespace Ternary

/-- A repeated fork at layer 1 lets the same three edges serve on
    opposite sides of the intermediate offsets. -/
theorem noSafe {l : Nat} (hl : 10000000 ≤ l) (w : Word) :
    ¬ Safe w l (denominator l) := by
  intro safe
  obtain ⟨base,hb,hs⟩ := row hl safe (slot l) (fun _ hi => slot_le hl hi)
  have h1 : ∀ a : Fin (81+1), ∃ t, Has w (base + slot l (4*a.val)) t :=
    fun a => hs (4*a.val) (by omega)
  obtain ⟨f,hf⟩ := Classical.skolem.mp h1
  obtain ⟨a,b,hab,he⟩ := repeatIndex (fun i => (f i).code) (fun _ => pack_lt _ _ _ _)
  have eq : f a = f b := Fork.eq_of_code he
  have tx := hf a
  have ty := hf b
  rw [← eq] at ty
  obtain ⟨u,hu⟩ := hs (4*a.val+1) (by omega)
  obtain ⟨v,hv⟩ := hs (4*a.val+2) (by omega)
  obtain ⟨s,hh⟩ := hs (4*a.val+3) (by omega)
  obtain ⟨hx,hx1,hx2,hx3⟩ := offsets l a.val
  rw [hx] at tx
  rw [(offsets l b.val).1] at ty
  rw [hx1] at hu
  rw [hx2] at hv
  rw [hx3] at hh
  have gap : 4*a.val*stride l + 4*stride l ≤ 4*b.val*stride l := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have right : 4*b.val*stride l + 4*stride l ≤ l := by
    rw [← Nat.add_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 4*b.val+4 ≤ 328 by omega)) (spacing hl)
  have m : stride l = 27000 + 3*(l/30000) := rfl
  have d : denominator l = l - l/30000 := rfl
  have st := edgeExclusion safe hh ty (by omega) (by omega) (by omega)
  have su := edgeExclusion safe hh hu (by omega) (by omega) (by omega)
  have tu := edgeExclusion safe tx hu (by omega) (by omega) (by omega)
  have tv := edgeExclusion safe ty hv (by omega) (by omega) (by omega)
  have uv := edgeExclusion safe hu hv (by omega) (by omega) (by omega)
  have tri := Fork.forced st su tu tv uv
  exact tripleExclusion safe hh hv (by omega) (by omega) (by omega) tri

/-- Explicit finite witness, with period and length of the excess. -/
theorem collision {l : Nat} (hl : 10000000 ≤ l) (w : Word) :
    ∃ x p r : Nat, l ≤ p ∧ 0 < r ∧ x+p+r ≤ 27000*l ∧
      p < denominator l * r ∧ Match w x (x+p) r := by
  apply Classical.byContradiction
  intro h
  apply noSafe hl w
  intro x y r hp hn he hm
  have hr : 0 < r := by
    by_cases hr : r = 0
    · rw [hr,Nat.mul_zero] at he
      omega
    · omega
  apply h
  exact ⟨x,y-x,r,by omega,hr,by omega,by omega,by rwa [show x+(y-x) = y by omega]⟩

end Ternary
