import Equations

namespace Nullity.Family

open SimpleGraph
open scoped Classical

variable {q : ℕ}

abbrev Code (q : ℕ) := Fin q × Option Bool → ℝ

noncomputable def value (z : Code q) (i : Fin q) (a : Bool) :=
  if a then -z (i,none) else z (i,none)

noncomputable def decode (z : Code q) : V q → ℝ
  | (i,a,none) => value z i a
  | (i,a,some true) => z (i,some a)
  | (i,a,some false) => value z i a - z (i,some a)

theorem decoded (z : Code q) : decode z ∈ kernel q := by
  have t : total (decode z)=0 := by simp [total,decode,value]
  have g (i : Fin q) (a : Bool) : pair (decode z) i a=value z i a := by
    simp [pair,decode]
  apply LinearMap.mem_ker.mpr
  ext ⟨i,a,_|u⟩
  · rw [Matrix.mulVecLin_apply,innerRow _ i a,t,g]
    simp [decode]
  rw [Matrix.mulVecLin_apply,outerRow _ i a u,g]
  cases a <;> simp [decode,value]

noncomputable def read (q : ℕ) : kernel q →ₗ[ℝ] Code q where
  toFun z
    | (i,none) => z.val (core i false)
    | (i,some a) => z.val (outerV i a true)
  map_add' := by intro x y; ext ⟨_,_|_⟩ <;> rfl
  map_smul' := by intro a x; ext ⟨_,_|_⟩ <;> rfl

theorem read_onto (q : ℕ) : Function.Surjective (read q) := by
  intro z
  refine ⟨⟨_,decoded z⟩,?_⟩
  ext ⟨_,_|_⟩ <;> rfl

theorem read_back (h : 2 ≤ q) (z : kernel q) : decode (read q z)=z.val := by
  have u (i : Fin q) (a : Bool) : value (read q z) i a=z.val (core i a) := by
    cases a
    · rfl
    change -z.val (core i false)=_
    linarith [opposite z i,totalZero h z]
  ext ⟨i,a,_|t⟩
  · exact u i a
  cases t
  · change value (read q z) i a - z.val (outerV i a true) = z.val (outerV i a false)
    rw [u]
    have w := innerZero z i a
    rw [pair,totalZero h z] at w
    linarith
  rfl

theorem read_one (h : 2 ≤ q) : Function.Injective (read q) := by
  intro u v e
  apply Subtype.ext
  rw [← read_back h u,← read_back h v,e]

theorem nullity (h : 2 ≤ q) : eta (graph q)=3*q := by
  let L := LinearEquiv.ofBijective (read q) ⟨read_one h, read_onto q⟩
  change Module.finrank ℝ (kernel q)=_
  rw [L.finrank_eq,Module.finrank_pi]
  simp [mul_comm]

end Nullity.Family
