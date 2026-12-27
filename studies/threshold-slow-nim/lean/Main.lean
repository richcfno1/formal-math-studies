import Policies

/-! Symmetry, transfer of the clock and concrete boundary cases. -/
namespace Threshold

theorem perm_cap {x y : Board} (h : x.Perm y) (t : Nat) : cap x t = cap y t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [cap_cons,cap_cons,ih]
  | swap => rw [cap_cons,cap_cons,cap_cons,cap_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem perm_rank {k : Nat} (hk : 0 < k) {x y : Board} (h : x.Perm y) :
    rank k x = rank k y :=
  Nat.le_antisymm (rank_compare hk (fun t => Nat.le_of_eq (perm_cap h t)))
    (rank_compare hk (fun t => Nat.le_of_eq (perm_cap h.symm t)))

theorem order_independent {k : Nat} (hk : 0 < k) {x y : Board} (h : x.Perm y) :
    (Losing (play k hk) x ↔ Losing (play k hk) y) ∧ remote k x = remote k y := by
  have hl : floorRank k x = floorRank k y := perm_rank hk (h.map _)
  have hh : ceilRank k x = ceilRank k y := perm_rank hk (h.map _)
  simp only [losing_iff hk, remote, hl, hh, iff_self, and_self]

theorem playable_iff {k : Nat} (hk : 0 < k) (x : Board) :
    Losing (playable k hk) x ↔ Losing (play k hk) x := by
  rw [Losing]
  conv => rhs; rw [Losing]
  constructor
  · exact fun h y hy hl => h _ ⟨y,hy,rfl⟩ ((losing_project hk _).mpr hl)
  · rintro h _ ⟨y,hy,rfl⟩ hl
    exact h y hy ((losing_project hk _).mp hl)

theorem playable_clock {k : Nat} (hk : 0 < k) : Clock (playable k hk) (remote k) := by
  intro x
  rw [playable_iff hk]
  constructor
  · intro hl
    obtain ⟨h,h'⟩ := (clock_correct hk x).1 hl
    constructor
    · rintro _ ⟨y,hy,rfl⟩
      rw [prune_remote hk]
      exact h y hy
    · rcases h' with he | ⟨y,hy,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨_,⟨y,hy,rfl⟩,by rw [prune_remote hk,he]⟩
  · intro hn
    obtain ⟨h,y,hy,hl,he⟩ := (clock_correct hk x).2 hn
    constructor
    · rintro _ ⟨z,hz,rfl⟩ hp
      rw [prune_remote hk]
      exact h z hz ((losing_project hk _).mp hp)
    · exact ⟨_,⟨y,hy,rfl⟩,(losing_project hk _).mpr hl,by rw [prune_remote hk,he]⟩

/-- On all boards one and the same formula is the unique remoteness. -/
theorem unique_clock {k : Nat} (hk : 0 < k) (r : Board → Nat) :
    Clock (play k hk) r ↔ r = remote k := by
  constructor
  · intro h; exact funext (h.unique (clock_correct hk))
  · rintro rfl; exact clock_correct hk

/-- The central-row counterexample with positive odd count reported
    by Shivam Patel. It has a second-player win in exactly two turns. -/
theorem five_stacks :
    let x := [1,1,2,2,2]
    Reduced 3 x ∧ Losing (playable 3 (by decide)) x ∧ ¬ Printed 3 x ∧ remote 3 x = 2 := by
  intro x
  have hr : Reduced 3 x := by
    intro a ha
    simp [x] at ha ⊢
    omega
  have ht : Triangle 3 x := by unfold Triangle x; decide
  refine ⟨hr,(grid (by decide) hr).mpr ht,?_,?_⟩
  · unfold Printed x; decide
  · rw [remote_grid (by decide) hr ht]; unfold x; decide

/-- The endpoint o=0 is independently necessary. -/
theorem four_stacks :
    let x := [2,2,2,2]
    Reduced 3 x ∧ Losing (playable 3 (by decide)) x ∧ ¬ Printed 3 x := by
  intro x
  have hr : Reduced 3 x := by
    intro a ha
    simp [x] at ha ⊢
    omega
  refine ⟨hr,(grid (by decide) hr).mpr ?_,?_⟩
  · unfold Triangle x; decide
  · unfold Printed x; decide

/-- Reading the grid before reducing the input can give a wrong answer. -/
theorem reduction_matters :
    let x := [1,1,2,4]
    Triangle 3 x ∧ prune 3 x = [1,1,2,2] ∧ ¬ Losing (play 3 (by decide)) x := by
  intro x
  have he : rank 3 x = 2 := by rw [rank_eq (by decide)]; unfold x; decide
  have hp : prune 3 x = [1,1,2,2] := by rw [prune,he]; rfl
  refine ⟨by unfold Triangle x; decide,hp,?_⟩
  rw [grid_all, hp]
  unfold Triangle
  decide

end Threshold
