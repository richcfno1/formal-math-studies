import Kernel

namespace Nullity.Family

open SimpleGraph
open scoped Classical

abbrev Short := Bool × Bool → ℝ

noncomputable def complete : Short →ₗ[ℝ] (V 1 → ℝ) where
  toFun z
    | (_,a,none) => z (a,false)
    | (_,a,some true) => z (a,true)
    | (_,a,some false) => -z (!a,false) - z (a,true)
  map_add' := by
    intro u v
    ext ⟨_,a,_|_|_⟩ <;> simp
    ring
  map_smul' := by
    intro k u
    ext ⟨_,a,_|_|_⟩ <;> simp
    ring

theorem shortKer (z : Short) : complete z ∈ kernel 1 := by
  have w : total (complete z)=z (true,false)+z (false,false) := by
    simp [total,complete,core]
  have u (i : Fin 1) (a : Bool) : pair (complete z) i a = -z (!a,false) := by
    simp [pair,outerV,complete]
  apply LinearMap.mem_ker.mpr
  ext ⟨i,a,_|t⟩
  · rw [Matrix.mulVecLin_apply,innerRow _ i a,u,w]
    cases a <;> simp [complete,core]
  rw [Matrix.mulVecLin_apply,outerRow _ i a t,u]
  simp [complete,core]

theorem shortInject : Function.Injective (complete.codRestrict (kernel 1) shortKer) := by
  intro x y h
  have e : complete x = complete y := congrArg Subtype.val h
  ext ⟨a,b⟩
  cases b
  · exact congrFun e (core 0 a)
  exact congrFun e (outerV 0 a true)

theorem shortNull : eta (graph 1)=4 := by
  have h := LinearMap.finrank_le_finrank_of_injective shortInject
  rw [Module.finrank_pi] at h
  have l : 4 ≤ eta (graph 1) := by simpa [eta,kernel] using h
  have u := allConnected (connected (q:=1) le_rfl) (by rw [order]; decide)
  rw [clique,domination,order] at u
  omega

theorem equality :
    2*eta (graph 1)+2*(graph 1).cliqueNum+gamma (graph 1) = 2*Fintype.card (V 1)+2 := by
  rw [shortNull,clique,domination,order]

end Nullity.Family
