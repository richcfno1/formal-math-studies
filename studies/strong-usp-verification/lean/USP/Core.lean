import USP.Arithmetic
import USP.Linearize
import USP.Support
import USP.Matching
import Mathlib.GroupTheory.Perm.Fin

namespace SUSP

theorem extraction {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (s : Equiv.Perm I) (hs : ∀ i, s i ≠ i) (hc : ∀ i j, ∃ n : ℕ, s^[n] i = j)
    (E : Edges I) [∀ i j k, Decidable (E i j k)] (hl : Linear E) :
    Strong (color s E) ↔ ¬ HasPM E := by
  have h : survives (color s E) = target s E :=
    funext fun i => funext fun j => funext fun k => propext (support s E hs hl i j k)
  rw [arithmetic_iff, h, target_iff s hc]

theorem rotation {n : ℕ} (h : 2 ≤ n) :
    (∀ i, finRotate n i ≠ i) ∧ (∀ i j, ∃ k : ℕ, (finRotate n)^[k] i = j) := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro i
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp [show 2 + k = k + 2 by omega]
  · intro i j
    refine ⟨(j-i).val, ?_⟩
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply]
    exact add_sub_cancel _ _

theorem relabel {I J : Type} (e : I ≃ J) (E : Edges J) :
    HasPM (fun i j k => E (e i) (e j) (e k)) ↔ HasPM E := by
  have liftM {U V : Type} (a : U ≃ V) (R : Edges V) (h : HasPM R) :
      HasPM (fun i j k => R (a i) (a j) (a k)) := by
    obtain ⟨M,H⟩ := h
    refine ⟨fun i j k => M (a i) (a j) (a k), ?_⟩
    constructor
    · exact fun h => H.sub h
    · intro i
      obtain ⟨u,v,hu⟩ := H.coverX (a i)
      exact ⟨a.symm u,a.symm v, by simpa using hu⟩
    · intro i
      obtain ⟨u,v,hu⟩ := H.coverY (a i)
      exact ⟨a.symm u,a.symm v, by simpa using hu⟩
    · intro i
      obtain ⟨u,v,hu⟩ := H.coverZ (a i)
      exact ⟨a.symm u,a.symm v, by simpa using hu⟩
    · exact fun h₁ h₂ => (H.uniqX h₁ h₂).imp (fun he => a.injective he) (fun he => a.injective he)
    · exact fun h₁ h₂ => (H.uniqY h₁ h₂).imp (fun he => a.injective he) (fun he => a.injective he)
    · exact fun h₁ h₂ => (H.uniqZ h₁ h₂).imp (fun he => a.injective he) (fun he => a.injective he)
  exact ⟨fun h => by simpa using liftM e.symm _ h, liftM e E⟩

end SUSP
