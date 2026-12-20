import Rules

namespace Slow

/-- A second description, indexed by a single 0–1 selection vector.
    All three lists have equal length. -/
def Selected (k : Nat) (x y : List Nat) :=
  ∃ b : List Nat, b.length = y.length ∧ (∀ a ∈ b, a ≤ 1) ∧ b.sum=k ∧
    List.zipWith (·+·) y b = x

variable {x y : List Nat} {k : Nat}

theorem selection (k : Nat) (x y : List Nat) : Step k x y ↔ Selected k x y := by
  constructor
  · intro t
    induction t with
    | nil => exact ⟨[],rfl,by simp,rfl,rfl⟩
    | skip a _ ih =>
      obtain ⟨b,h,g,s,t⟩ := ih
      exact ⟨0::b,by simp [h],by simpa using g,by simp [s],by simp [t]⟩
    | take a _ ih =>
      obtain ⟨b,h,g,s,t⟩ := ih
      exact ⟨1::b,by simp [h],by simpa using g,by simp [s,Nat.add_comm],by simp [t]⟩
  · rintro ⟨b,h,g,rfl,rfl⟩
    induction b generalizing y with
    | nil =>
      cases y with
      | nil => exact .nil
      | cons => simp at h
    | cons a b ih =>
      cases y with
      | nil => simp at h
      | cons z zs =>
        simp only [List.length_cons,Nat.succ.injEq] at h
        rw [List.forall_mem_cons] at g
        have t := ih zs h g.2
        rcases Nat.eq_zero_or_pos a with e|e
        · rw [e]
          simpa using Step.skip z t
        · rw [show a=1 by omega]
          simpa [Nat.add_comm] using Step.take z t

theorem exact_move (p : 0<k) : Move k x y ↔ Selected k x y :=
  (and_iff_right p).trans (selection k x y)

end Slow
