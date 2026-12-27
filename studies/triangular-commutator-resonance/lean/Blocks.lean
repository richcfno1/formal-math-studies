import Complete
import Mathlib.Tactic.Abel

noncomputable section
namespace Pinned
open Module Submodule LinearMap
variable {F U V W X Y : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

def bracket (A B : U →ₗ[F] U) := A.comp B - B.comp A

/-- Adding scalar multiples of the identity to either operand is harmless. -/
theorem scalar_shift (A B : U →ₗ[F] U) (a b : F) :
    bracket (A + a • LinearMap.id) (B + b • LinearMap.id) = bracket A B := by
  ext x
  simp only [bracket,LinearMap.sub_apply,comp_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,map_add,map_smul,
    smul_add,smul_smul,mul_comm b a]
  abel

/-- On Y × U × X the two exterior diagonal blocks are zero. -/
def block (A : U →ₗ[F] U) (r : U →ₗ[F] Y) (c : X →ₗ[F] U) (d : X →ₗ[F] Y) :
    Y × U × X →ₗ[F] Y × U × X :=
  LinearMap.coprod 0 ((r.coprod d).prod ((A.coprod c).prod 0))

def output (M : U × X →ₗ[F] U × Y) : Y × U × X →ₗ[F] Y × U × X :=
  LinearMap.coprod 0 (((LinearMap.snd F U Y).comp M).prod
    (((LinearMap.fst F U Y).comp M).prod 0))

theorem block_apply (A : U →ₗ[F] U) (r : U →ₗ[F] Y) (c : X →ₗ[F] U) (d : X →ₗ[F] Y)
    (y : Y) (u : U) (x : X) :
    block A r c d (y,u,x) = (r u + d x,A u + c x,0) := by
  simp [block]

theorem output_apply (M : U × X →ₗ[F] U × Y) (y : Y) (u : U) (x : X) :
    output M (y,u,x) = ((M (u,x)).2,(M (u,x)).1,0) := by
  simp [output]

theorem output_inj {M N : U × X →ₗ[F] U × Y} (h : output M = output N) : M = N := by
  apply LinearMap.ext
  rintro ⟨u,x⟩
  have he := DFunLike.congr_fun h (0,u,x)
  rw [output_apply,output_apply,Prod.mk.injEq,Prod.mk.injEq] at he
  exact Prod.ext he.2.1 he.1

def stack (A B : U →ₗ[F] U) := A.prod B
def row (A B : U →ₗ[F] U) := (-B).coprod A

def firstFactor (A B : U →ₗ[F] U) (c d : X →ₗ[F] U) :=
  (A.coprod c).prod (B.coprod d)

def lastFactor (A B : U →ₗ[F] U) (s t : U →ₗ[F] Y) :=
  (row A B).prod ((-t).coprod s)

theorem corner_product (A B : U →ₗ[F] U) : (row A B).comp (stack A B) = bracket A B := by
  ext x
  change -(B (A x)) + A (B x) = A (B x) - B (A x)
  abel

theorem block_product (A B : U →ₗ[F] U) (s t : U →ₗ[F] Y) (c d : X →ₗ[F] U)
    (e f : X →ₗ[F] Y) :
    bracket (block A s c e) (block B t d f) =
    output ((lastFactor A B s t).comp (firstFactor A B c d)) := by
  apply LinearMap.ext
  rintro ⟨y,u,x⟩
  simp only [bracket,LinearMap.sub_apply,comp_apply,block_apply,output_apply,map_zero,add_zero,
    Prod.mk_sub_mk,sub_self]
  simp [lastFactor,firstFactor,row,sub_eq_add_neg,add_comm]

theorem first_pin (A B : U →ₗ[F] U) (c d : X →ₗ[F] U) :
    (firstFactor A B c d).comp (inl F U X) = stack A B := by
  ext <;> simp [firstFactor,stack]

theorem last_pin (A B : U →ₗ[F] U) (s t : U →ₗ[F] Y) :
    (LinearMap.fst F U Y).comp (lastFactor A B s t) = row A B := rfl

theorem first_free {L : U × X →ₗ[F] U × U} {A B : U →ₗ[F] U}
    (h : L.comp (inl F U X) = stack A B) :
    ∃ c d, firstFactor A B c d = L := by
  let C := L.comp (inr F U X)
  refine ⟨(LinearMap.fst F U U).comp C,(LinearMap.snd F U U).comp C,?_⟩
  apply LinearMap.ext
  rintro ⟨u,x⟩
  have he : L (u,0) = (A u,B u) := DFunLike.congr_fun h u
  have hm := map_add L (u,0) (0,x)
  simp only [Prod.mk_add_mk,add_zero,zero_add,he] at hm
  exact hm.symm

theorem last_free {R : U × U →ₗ[F] U × Y} {A B : U →ₗ[F] U}
    (h : (LinearMap.fst F U Y).comp R = row A B) :
    ∃ s t, lastFactor A B s t = R := by
  let g := (LinearMap.snd F U Y).comp R
  refine ⟨g.comp (inr F U U),-(g.comp (inl F U U)),?_⟩
  apply LinearMap.ext
  rintro ⟨u,v⟩
  apply Prod.ext
  · exact (DFunLike.congr_fun h (u,v)).symm
  · have hm := map_add g (u,0) (0,v)
    simp only [Prod.mk_add_mk,add_zero,zero_add] at hm
    rw [lastFactor,neg_neg]
    exact hm.symm

end Pinned
