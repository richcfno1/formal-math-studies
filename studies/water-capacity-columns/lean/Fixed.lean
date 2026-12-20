import Plateau
import Columns

namespace Water
open scoped Classical
noncomputable section
variable {N n m i q : ℕ}

/-- Uniform mass on the distinct rearrangements of a specified word. -/
def fixed (f : Word n m) : Weight n m :=
  fun g => if ∃ σ : Equiv.Perm (Fin n), g = f ∘ σ then 1 else 0

theorem fixed_nonneg (f g : Word n m) : 0 ≤ fixed f g := by
  unfold fixed
  split <;> simp

theorem fixed_exchange (f : Word n m) : Exchangeable (fixed f) := by
  intro σ g
  have h : (∃ τ : Equiv.Perm (Fin n), g ∘ σ = f ∘ τ) ↔
      ∃ τ : Equiv.Perm (Fin n), g = f ∘ τ := by
    constructor
    · rintro ⟨τ,e⟩
      refine ⟨σ.symm.trans τ,?_⟩
      funext j
      simpa using congrFun e (σ.symm j)
    · rintro ⟨τ,rfl⟩
      exact ⟨σ.trans τ,rfl⟩
  simp [fixed,h]

theorem fixed_possible (f : Word (N+1) m) (u : ℕ → ℝ) :
    Possible (fixed f) u q ↔
      ∃ i j, j+1 < m ∧ u j < u (j+1) ∧ walls f i (j+1) = q := by
  constructor
  · rintro ⟨g,i,j,p,d,b,r⟩
    have t : ∃ σ : Equiv.Perm (Fin (N+1)), g = f ∘ σ := by
      by_contra h
      simp [fixed,h] at p
    obtain ⟨σ,rfl⟩ := t
    rw [walls_perm] at r
    exact ⟨σ i,j,d,b,r⟩
  · rintro ⟨i,j,d,b,r⟩
    have t : ∃ σ : Equiv.Perm (Fin (N+1)), f = f ∘ σ := ⟨Equiv.refl _,rfl⟩
    exact ⟨f,i,j,by simp [fixed,t],d,b,r⟩

def countOK (f : Word (N+1) m) (q : ℕ) :=
  2 ≤ q ∧ ∃ i d, 0 < d ∧ d < m ∧ walls f i d = q

theorem fixed_active (f : Word (N+1) m) (r : ℕ) :
    Active (fixed f) (fun d => d) r ↔ ∃ q, countOK f q ∧ r+q ≤ N := by
  constructor
  · rintro ⟨q,v,b,rq⟩
    obtain ⟨i,j,d,_,t⟩ := (fixed_possible f _).mp v
    exact ⟨q,⟨b,i,j+1,by omega,d,t⟩,rq⟩
  · rintro ⟨q,⟨b,i,d,h,l,t⟩,rq⟩
    refine ⟨q,(fixed_possible f _).mpr ⟨i,d-1,by omega,?_,?_⟩,b,rq⟩
    · exact Nat.cast_lt.mpr (by omega)
    · rwa [Nat.sub_add_cancel h]

theorem fixed_peak (f : Word (N+1) m) (p : i ≤ N) :
    Peak N (total (fixed f)) i ↔
      N ≤ 2*min i (N-i)+1 ∨ ¬∃ q, countOK f q ∧ min i (N-i)+q ≤ N := by
  rw [← fixed_active]
  exact peak_iff (fixed_exchange f) (fixed_nonneg f)
    (u := fun d => d) (fun _ _ h => Nat.cast_le.mpr h) p

theorem plateau (f : Word (N+1) m) (p : i ≤ N) (b : countOK f q)
    (c : ∀ t, countOK f t → q ≤ t) :
    Peak N (total (fixed f)) i ↔
      min (N/2) (N+1-q) ≤ min i (N-i) := by
  rw [fixed_peak f p]
  constructor
  · rintro (v|v)
    · omega
    · by_contra e
      exact v ⟨q,b,by omega⟩
  · intro h
    by_cases v : N ≤ 2*min i (N-i)+1
    · exact .inl v
    right
    rintro ⟨t,z,e⟩
    have := c t z
    omega

end
end Water
