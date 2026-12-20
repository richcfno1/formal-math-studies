import Grid

namespace Grid

variable {n : ℕ}

def span (x y : ℕ) := (x-y)+(y-x)

def D (v w : V n) := span v.1.val w.1.val + span v.2.val w.2.val

theorem unit (v w : V n) : Adj v w ↔ D v w = 1 := by
  unfold Adj Step X Y D span
  omega

theorem diagonal (v w : V n) : D v w=0 ↔ v=w := by
  constructor
  · intro h
    unfold D span at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rintro rfl
    simp [D,span]

theorem tri_span (x y z : ℕ) : span x z ≤ span x y + span y z := by
  unfold span
  omega

theorem tri (v w u : V n) : D v u ≤ D v w + D w u := by
  unfold D
  have := tri_span v.1.val w.1.val u.1.val
  have := tri_span v.2.val w.2.val u.2.val
  omega

theorem towards {x y : Fin n} (ne : x ≠ y) :
    ∃ a : Fin n, span x.val a.val = 1 ∧ span a.val y.val+1=span x.val y.val := by
  unfold span
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨⟨x.val+1,by omega⟩,by simp,by simp; omega⟩
  · exact ⟨⟨x.val-1,by omega⟩,by simp; omega,by simp; omega⟩

theorem advance {v w : V n} (ne : v ≠ w) :
    ∃ u, Adj v u ∧ D u w+1=D v w := by
  by_cases h : v.1=w.1
  · obtain ⟨a,e,t⟩ := towards (show v.2 ≠ w.2 from fun g => ne (Prod.ext h g))
    refine ⟨(v.1,a),(unit _ _).mpr ?_,?_⟩
    · simp [D,e,show span v.1.val v.1.val=0 by simp [span]]
    · simp [D,add_assoc,t]
  · obtain ⟨a,e,t⟩ := towards h
    refine ⟨(a,v.2),(unit _ _).mpr ?_,?_⟩
    · simp [D,e,show span v.2.val v.2.val=0 by simp [span]]
    · simp [D]
      omega

theorem contract (f : V n → V n) (hf : ∀ v w, Adj v w → Adj (f v) (f w))
    (v w : V n) : D (f v) (f w) ≤ D v w := by
  by_cases h : v=w
  · subst w
    rw [(diagonal v v).mpr rfl,(diagonal (f v) (f v)).mpr rfl]
  obtain ⟨a,e,s⟩ := advance h
  have c := contract f hf a w
  have d := tri (f v) (f a) (f w)
  rw [(unit _ _).mp (hf _ _ e)] at d
  omega
termination_by D v w
decreasing_by omega

theorem isometry (f : Auto n) (v w : V n) : D (f.val v) (f.val w)=D v w := by
  apply le_antisymm (contract f.val (fun x y => (f.property x y).mpr) _ _)
  have h : ∀ x y, Adj x y → Adj (f.val.symm x) (f.val.symm y) := by
    intro x y h
    exact (f.property _ _).mp (by simpa)
  simpa using contract f.val.symm h (f.val v) (f.val w)

end Grid
