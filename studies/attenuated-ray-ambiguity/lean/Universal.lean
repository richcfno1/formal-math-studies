import Drop

namespace RayMask

abbrev Scenarios := List (List Channel)

def Full (S : Mask) (A : Scenarios) (L : List Probe) :=
  ∀ l ∈ A, ∀ J : List Probe, J.Sublist L →
    Module.finrank ℚ (residual (ghosts S l) J) = (core S l).card - J.length

def constraints (S : Mask) (A : Scenarios) (L : List Probe) : List Space :=
  (A.product L.sublists).map (fun p => residual (ghosts S p.1) p.2)

variable {S : Mask} {A : Scenarios} {P : Probe} {L : List Probe}

theorem count (S : Mask) (A : Scenarios) (L : List Probe) :
    (constraints S A L).length = A.length * 2^L.length := by
  rw [constraints,List.length_map]
  unfold List.product
  induction A with
  | nil => simp
  | cons a A ih => simp [ih,List.length_sublists,add_mul,add_comm]

theorem listed (U : Space) : U ∈ constraints S A L ↔
    ∃ l ∈ A, ∃ J : List Probe, J.Sublist L ∧ residual (ghosts S l) J = U := by
  simp [constraints,List.mem_sublists]
  constructor
  · rintro ⟨l,J,⟨ha,hb⟩,he⟩
    exact ⟨l,ha,J,hb,he⟩
  · rintro ⟨l,ha,J,hb,he⟩
    exact ⟨l,J,⟨ha,hb⟩,he⟩

theorem all_on (F : Grid) (U : Space) (h : U ∈ constraints S A L) (hx : F ∈ U) :
    On S F := by
  obtain ⟨l,_,J,_,rfl⟩ := (listed U).mp h
  obtain ⟨x,rfl⟩ := subspace _ _ hx
  rw [synth_eq]
  exact weave_on (embedded _)

theorem full_step (hl : Full S A L)
    (hp : ∀ U ∈ constraints S A L, U ≠ ⊥ → Detects U P) : Full S A (P::L) := by
  intro l ha J hj
  cases hj with
  | cons _ h => exact hl l ha _ h
  | @cons_cons J _ _ h =>
    have hu : residual (ghosts S l) J ∈ constraints S A L :=
      (listed _).mpr ⟨l,ha,J,h,rfl⟩
    rw [residual,after_one (hp _ hu),hl l ha J h,List.length_cons]
    omega

/-- One nonnegative integer design works for all masks of surviving
registers in A and for every sublist of the extra probes. -/
theorem universal (S : Mask) (A : Scenarios) (m : ℕ) :
    ∃ L : List Probe, L.length = m ∧ Full S A L ∧
      ∀ P ∈ L, BoundedMask S (A.length * 2^(m-1)) P := by
  induction m with
  | zero =>
    refine ⟨[],rfl,?_,by simp⟩
    intro l _ J h
    have : J = [] := by simpa using h
    subst J
    exact dimension S l
  | succ m ih =>
    obtain ⟨L,he,hl,hb⟩ := ih
    obtain ⟨P,hp,hx⟩ := witness_row S (constraints S A L) (fun U h F => all_on F U h)
    rw [count,he] at hp
    refine ⟨P::L,by simp [he],full_step hl hx,?_⟩
    intro Q hq
    rcases List.mem_cons.mp hq with rfl | h
    · exact hp
    · obtain ⟨c,hc,hh⟩ := hb Q h
      exact ⟨c,fun a ha => (hc a ha).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (by omega))),hh⟩

theorem rank_floor (S : Mask) (l : List Channel) (J : List Probe) :
    (core S l).card - J.length ≤ Module.finrank ℚ (residual (ghosts S l) J) := by
  rw [← dimension]
  exact lower_bound J

end RayMask
