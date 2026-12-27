import Rows

namespace RayMask

def residual (U : Space) : List Probe → Space
  | [] => U
  | P::L => residual U L ⊓ LinearMap.ker P

variable {U V : Space} {P : Probe} {F : Grid} {L : List Probe}

theorem residual_iff : F ∈ residual U L ↔ F ∈ U ∧ ∀ P ∈ L, P F = 0 := by
  induction L with
  | nil => simp [residual]
  | cons P L ih =>
    change (F ∈ residual U L ∧ P F = 0) ↔ _
    rw [ih]
    simp only [List.forall_mem_cons]
    exact and_assoc.trans (and_congr_right fun _ => and_comm)

theorem subspace (U : Space) (L : List Probe) : residual U L ≤ U :=
  fun _ hx => (residual_iff.mp hx).1

instance residualFinite (U : Space) [FiniteDimensional ℚ U] (L : List Probe) :
    FiniteDimensional ℚ (residual U L) :=
  Submodule.finiteDimensional_of_le (subspace U L)

theorem hyperplane [FiniteDimensional ℚ U] (P : Probe) :
    Module.finrank ℚ (U ⊓ LinearMap.ker P : Space) + 1 ≥ Module.finrank ℚ U := by
  let f := P.domRestrict U
  let A := (LinearMap.ker f).map U.subtype
  have he : A = U ⊓ LinearMap.ker P := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hp⟩
      exact ⟨⟨x,hx⟩,hp,rfl⟩
  have hr := f.finrank_range_add_finrank_ker
  have hs : Module.finrank ℚ (LinearMap.range f) ≤ 1 := by
    simpa using (LinearMap.range f).finrank_le
  have hk : Module.finrank ℚ A = Module.finrank ℚ (LinearMap.ker f) :=
    by
      let g := U.subtype.comp (LinearMap.ker f).subtype
      have hg : Function.Injective g := U.subtype_injective.comp (LinearMap.ker f).subtype_injective
      have hr' : A = LinearMap.range g := by
        ext v
        constructor
        · rintro ⟨y,hy,rfl⟩
          exact ⟨⟨y,hy⟩,rfl⟩
        · rintro ⟨y,rfl⟩
          exact ⟨y.val,y.property,rfl⟩
      rw [hr',LinearMap.finrank_range_of_inj hg]
  rw [← he,hk]
  omega

theorem after_one [FiniteDimensional ℚ U] (h : U ≠ ⊥ → Detects U P) :
    Module.finrank ℚ (U ⊓ LinearMap.ker P : Space) = Module.finrank ℚ U - 1 := by
  by_cases hz : U = ⊥
  · subst U
    simp
  obtain ⟨x,hx,hn⟩ := h hz
  have hs : U ⊓ LinearMap.ker P < U :=
    lt_of_le_of_ne inf_le_left (fun he => hn ((show x ∈ U ⊓ LinearMap.ker P from he.symm ▸ hx).2))
  have := Submodule.finrank_lt_finrank_of_lt hs
  have := hyperplane (U := U) P
  omega

theorem lower_bound [FiniteDimensional ℚ U] (L : List Probe) :
    Module.finrank ℚ U - L.length ≤ Module.finrank ℚ (residual U L) := by
  induction L with
  | nil => exact le_rfl
  | cons P L ih =>
    rw [residual,List.length_cons]
    have := hyperplane (U := residual U L) P
    omega

end RayMask
