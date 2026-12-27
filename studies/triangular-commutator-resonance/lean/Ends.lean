import Waring
import RepairCorner

noncomputable section
namespace Pinned
open Module Submodule LinearMap
variable {F U V W X Y : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

def pureCorner (F : Type*) [Field F] (U : Type*) [AddCommGroup U] [Module F U]
    {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    (C : X →ₗ[F] Y) : U × X →ₗ[F] U × Y :=
  (LinearMap.inr F U Y).comp (C.comp (LinearMap.snd F U X))

theorem pure_left (C : X →ₗ[F] Y) :
    (pureCorner F U C).comp (inl F U X) = 0 := by
  ext <;> simp [pureCorner]

theorem pure_top (C : X →ₗ[F] Y) :
    (LinearMap.fst F U Y).comp (pureCorner F U C) = 0 := by
  ext <;> simp [pureCorner]

theorem pure_ranks (C : X →ₗ[F] Y) : inner (pureCorner F U C) = 0 ∧
    leftRank (pureCorner F U C) = 0 ∧ topRank (pureCorner F U C) = 0 := by
  rw [inner,leftRank,topRank,pure_left,pure_top,rk,rk,range_zero,range_zero,dim_bot,dim_bot]
  simp

theorem pure_rank [FiniteDimensional F Y] (C : X →ₗ[F] Y) : rk (pureCorner F U C) = rk C := by
  have he : range (pureCorner F U C) = (range C).map (inr F U Y) := by
    rw [pureCorner,range_comp,range_comp,range_eq_top.mpr snd_surjective,Submodule.map_top]
  have h := rank_image (inr F U Y) (range C)
  rw [ker_eq_bot.mpr inr_injective,inf_bot_eq,dim_bot,add_zero] at h
  rw [rk,he]
  exact h

variable [FiniteDimensional F U] [FiniteDimensional F X] [FiniteDimensional F Y]

theorem pure_image (A B : U →ₗ[F] U) (C : X →ₗ[F] Y) :
    Completed A B (pureCorner F U C) ↔ bracket A B = 0 ∧ rk C ≤ slack A B := by
  obtain ⟨h1,h2,h3⟩ := pure_ranks (U := U) C
  rw [commutator_image,Boundary,pure_rank,h1,h2,h3,pure_left,pure_top]
  simp

theorem zero_middle (C : X →ₗ[F] Y) :
    Completed 0 0 (pureCorner F U C) ↔ rk C ≤ 2 * finrank F U := by
  have hs : stack (0 : U →ₗ[F] U) 0 = 0 := by ext <;> simp [stack]
  have hr : row (0 : U →ₗ[F] U) 0 = 0 := by ext <;> simp [row]
  rw [pure_image,slack,hs,hr]
  rw [rk,rk,rk,range_zero,range_zero,dim_bot,dim_bot]
  simp [bracket]

theorem pure_width (m : ℕ) [NeZero m] (A B : U →ₗ[F] U)
    (hd : Function.Injective (stack A B)) (he : Function.Surjective (row A B))
    (hc : bracket A B = 0) (C : X →ₗ[F] Y) :
    Many (fun _ : Fin m => A) (fun _ => B) (pureCorner F U C) ↔
      2 * finrank F U + rk C ≤ m * (2 * finrank F U) := by
  obtain ⟨h1,h2,h3⟩ := pure_ranks (U := U) C
  rw [repeated m A B hd he,hc,h1,h2,h3,pure_rank]
  simp

/-- At dimension one the minimum number of summands grows without bound. -/
theorem width_family (F : Type*) [Field F] (m n : ℕ) [NeZero m] :
    Many (fun _ : Fin m => (LinearMap.id : F →ₗ[F] F)) (fun _ => 0)
      (pureCorner F F (LinearMap.id : (Fin n → F) →ₗ[F] (Fin n → F))) ↔ 2+n ≤ 2*m := by
  have hd : Function.Injective (stack (LinearMap.id : F →ₗ[F] F) 0) :=
    fun _ _ h => congrArg Prod.fst h
  have he : Function.Surjective (row (LinearMap.id : F →ₗ[F] F) 0) := by
    exact fun x => ⟨(0,x),by simp [row]⟩
  rw [pure_width m _ _ hd he (by simp [bracket]),injective_rank Function.injective_id]
  simp [mul_comm m 2]

end Pinned
