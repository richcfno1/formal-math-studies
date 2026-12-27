import Universal
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-! Concrete quotients of the free algebra, with either or both powers killed. -/
namespace WeylWalk
open Step

noncomputable section
variable (K : Type) [Field K]

def gen : Step → FreeAlgebra K Step := FreeAlgebra.ι K

inductive Relations (A B : ℕ) : FreeAlgebra K Step → FreeAlgebra K Step → Prop
  | exchange : Relations A B (gen K D * gen K U) (gen K U * gen K D + 1)
  | upper : A ≠ 0 → Relations A B (gen K U ^ A) 0
  | lower : B ≠ 0 → Relations A B (gen K D ^ B) 0

abbrev QuotientW (A B : ℕ) := RingQuot (Relations K A B)

def generator (A B : ℕ) (s : Step) : QuotientW K A B :=
  RingQuot.mkAlgHom K (Relations K A B) (gen K s)

def image (A B : ℕ) := act (generator K A B U) (generator K A B D)

theorem rel_comm (A B : ℕ) :
    generator K A B D * generator K A B U =
      generator K A B U * generator K A B D + 1 := by
  simpa only [generator,map_mul,map_add,map_one] using
    RingQuot.mkAlgHom_rel K (Relations.exchange (K := K) (A := A) (B := B))

theorem rel_up (A B : ℕ) (h : A ≠ 0) : generator K A B U ^ A = 0 := by
  simpa only [generator,map_pow,map_zero] using
    RingQuot.mkAlgHom_rel K (Relations.upper (K := K) (B := B) h)

theorem rel_down (A B : ℕ) (h : B ≠ 0) : generator K A B D ^ B = 0 := by
  simpa only [generator,map_pow,map_zero] using
    RingQuot.mkAlgHom_rel K (Relations.lower (K := K) (A := A) h)

theorem transfer {A B : ℕ} {R : Type} [Ring R] [Algebra K R] (u d : R)
    (he : d*u=u*d+1) (hu : A ≠ 0 → u^A=0) (hd : B ≠ 0 → d^B=0) :
    ∃ F : QuotientW K A B →ₐ[K] R, ∀ w, F (image K A B w) = act u d w := by
  let f := FreeAlgebra.lift K (operator u d)
  have h : ∀ ⦃x y⦄, Relations K A B x y → f x = f y := by
    intro x y rel
    cases rel with
    | exchange => simpa [gen,f,operator] using he
    | upper h => simpa [gen,f,operator] using hu h
    | lower h => simpa [gen,f,operator] using hd h
  let F : QuotientW K A B →ₐ[K] R := RingQuot.liftAlgHom K ⟨f,h⟩
  have hg (s : Step) : F (generator K A B s) = operator u d s := by
    unfold generator F
    rw [RingQuot.liftAlgHom_mkAlgHom_apply]
    exact FreeAlgebra.lift_ι_apply (operator u d) s
  refine ⟨F,fun w => ?_⟩
  unfold image
  induction w with
  | nil => exact map_one _
  | cons s w ih =>
    rw [act,map_mul,ih,act]
    congr 1
    cases s
    · exact hg U
    · exact hg D

theorem presented (A B : ℕ) (w v : Word) :
    image K A B w = image K A B v ↔ Same K A B w v := by
  constructor
  · intro e R _ _ u d h hu hd
    obtain ⟨F,hF⟩ := transfer K u d h hu hd
    rw [←hF,e,hF]
  intro e
  exact e _ _ _ (rel_comm K A B) (rel_up K A B) (rel_down K A B)

theorem word_tests (p N : ℕ) [CharP K p] (hp : 0 < p) (h : p ∣ N) (w v : Word) :
    image K N p w = image K N p v ↔ Tests p N w v :=
  (presented K N p w v).trans (quotient_iff K hp h w v)

theorem dual_tests (p N : ℕ) [CharP K p] (hp : 0 < p) (h : p ∣ N) (w v : Word) :
    image K p N w = image K p N v ↔ Tests p N (dual w) (dual v) :=
  (presented K p N w v).trans (dual_iff K hp h w v)

end
end WeylWalk
