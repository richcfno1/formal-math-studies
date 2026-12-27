import Border

noncomputable section
namespace Pinned
open Module Submodule LinearMap
variable {F U V W X Y : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

variable {Λ : Type*} [Fintype Λ]

def Many (A B : Λ → U →ₗ[F] U) (M : U × X →ₗ[F] U × Y) : Prop :=
  ∃ N : Λ → U × X →ₗ[F] U × Y, (∀ j, Completed (A j) (B j) (N j)) ∧ ∑ j, N j = M

def collect (L : Λ → X →ₗ[F] W) : X →ₗ[F] Λ → W := LinearMap.pi L
def combine (R : Λ → W →ₗ[F] Y) : (Λ → W) →ₗ[F] Y :=
  ∑ j, (R j).comp (LinearMap.proj j)

def columns (A B : Λ → U →ₗ[F] U) := collect (fun j => stack (A j) (B j))
def rows (A B : Λ → U →ₗ[F] U) := combine (fun j => row (A j) (B j))

theorem combine_eval (R : Λ → W →ₗ[F] Y) (x : Λ → W) :
    combine R x = ∑ j, R j (x j) := by
  rw [combine,LinearMap.sum_apply]
  rfl

theorem combine_single [DecidableEq Λ] (R : Λ → W →ₗ[F] Y) (j : Λ) (w : W) :
    combine R (Pi.single j w) = R j w := by
  rw [combine_eval,Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem collect_product (L : Λ → X →ₗ[F] W) (R : Λ → W →ₗ[F] Y) :
    (combine R).comp (collect L) = ∑ j, (R j).comp (L j) := by
  apply LinearMap.ext
  intro x
  rw [comp_apply,combine_eval,LinearMap.sum_apply]
  rfl

theorem combine_all [DecidableEq Λ] (R : (Λ → W) →ₗ[F] Y) :
    combine (fun j => R.comp (LinearMap.single F (fun _ => W) j)) = R := by
  apply LinearMap.ext
  intro x
  rw [combine_eval]
  change (∑ j, R (Pi.single j (x j))) = R x
  rw [← map_sum,LinearMap.sum_single_apply]

variable {A B : Λ → U →ₗ[F] U} {M : U × X →ₗ[F] U × Y}

theorem many_product :
    Many A B M ↔ ∃ L R, PinnedPair (inl F U X) (LinearMap.fst F U Y)
      (columns A B) (rows A B) M L R := by
  classical
  constructor
  · rintro ⟨N,hN,rfl⟩
    choose L R he using fun j => completed_fiber.mp (hN j)
    have h := fun j => fiber_pinned.mp (he j)
    refine ⟨collect L,combine R,?_,?_,?_⟩
    · apply LinearMap.ext
      intro u
      funext j
      exact DFunLike.congr_fun (h j).1 u
    · apply LinearMap.ext
      intro v
      rw [comp_apply,combine_eval,map_sum,rows,combine_eval]
      exact Finset.sum_congr rfl (fun j _ => DFunLike.congr_fun (h j).2.1 (v j))
    · rw [collect_product]
      exact Finset.sum_congr rfl (fun j _ => (h j).2.2)
  · rintro ⟨L,R,hl,hr,he⟩
    let l (j : Λ) := (LinearMap.proj j).comp L
    let r (j : Λ) := R.comp (LinearMap.single F (fun _ => U × U) j)
    refine ⟨fun j => (r j).comp (l j),?_,?_⟩
    · intro j
      refine completed_fiber.mpr ⟨l j,r j,fiber_pinned.mpr ⟨?_,?_,rfl⟩⟩
      · apply LinearMap.ext
        intro u
        exact congrFun (DFunLike.congr_fun hl u) j
      · apply LinearMap.ext
        intro w
        exact (DFunLike.congr_fun hr (Pi.single (M := fun _ : Λ => U × U) j w)).trans (combine_single (fun k => row (A k) (B k)) j w)
    · rw [← collect_product,show combine r = R from combine_all R]
      exact he

variable [FiniteDimensional F U] [FiniteDimensional F X] [FiniteDimensional F Y]

theorem many_test :
    Many A B M ↔
      Agrees (inl F U X) (LinearMap.fst F U Y) (columns A B) (rows A B) M ∧
      rk (columns A B) + rk (rows A B) + rk M ≤
        Fintype.card Λ * (2 * finrank F U) + leftRank M + topRank M := by
  rw [many_product,product_test inl_injective fst_surjective,Capacity]
  simp [finrank_pi_fintype,finrank_prod,two_mul,leftRank,topRank]

theorem many_transverse (hd : Function.Injective (columns A B)) (he : Function.Surjective (rows A B)) :
    Many A B M ↔
      (∑ j, bracket (A j) (B j)) = inner M ∧
      2 * finrank F U + rk M ≤ Fintype.card Λ * (2 * finrank F U) + leftRank M + topRank M := by
  have hc : (rows A B).comp (columns A B) = ∑ j, bracket (A j) (B j) := by
    rw [rows,columns,collect_product]
    exact Finset.sum_congr rfl (fun _ _ => corner_product ..)
  rw [many_test,Agrees,hc,ker_eq_bot.mpr hd,range_eq_top.mpr he,
    injective_rank hd,surjective_rank he,two_mul]
  simp [inner]

theorem repeated (m : ℕ) [NeZero m] (D E : U →ₗ[F] U)
    (hd : Function.Injective (stack D E)) (he : Function.Surjective (row D E)) :
    Many (fun _ : Fin m => D) (fun _ => E) M ↔
      m • bracket D E = inner M ∧ 2 * finrank F U + rk M ≤
        m * (2 * finrank F U) + leftRank M + topRank M := by
  have h1 : Function.Injective (columns (fun _ : Fin m => D) (fun _ => E)) :=
    fun _ _ h => hd (congrFun h 0)
  have h2 : Function.Surjective (rows (fun _ : Fin m => D) (fun _ => E)) := by
    intro u
    obtain ⟨w,rfl⟩ := he u
    exact ⟨Pi.single 0 w,combine_single _ _ _⟩
  rw [many_transverse h1 h2,Finset.sum_const,Finset.card_univ,Fintype.card_fin]

end Pinned
