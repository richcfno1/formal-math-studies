import Capacity

/-! Normal play, the winner-fast / loser-slow clock, and the playable quotient. -/
namespace Threshold

structure Arena where
  edge : Board → Board → Prop
  smaller : ∀ {x y}, edge x y → y.sum < x.sum

def play (k : Nat) (hk : 0 < k) : Arena :=
  ⟨Move k, fun h => h.smaller hk⟩

def Losing (G : Arena) (x : Board) : Prop :=
  ∀ y, G.edge x y → ¬ Losing G y
termination_by x.sum
decreasing_by exact G.smaller (by assumption)

def Kernel (G : Arena) (P : Board → Prop) : Prop :=
  ∀ x, P x ↔ ∀ y, G.edge x y → ¬ P y

theorem Kernel.correct {G : Arena} {P : Board → Prop} (h : Kernel G P) (x : Board) :
    Losing G x ↔ P x := by
  rw [Losing, h x]
  constructor
  · intro h1 y he hy
    exact h1 y he ((h.correct y).mpr hy)
  · intro h1 y he hy
    exact h1 y he ((h.correct y).mp hy)
termination_by x.sum
decreasing_by all_goals exact G.smaller he

/-- Bellman conditions for remoteness. At a losing node delay as long
    as possible. At a winning node minimize among moves to losing nodes. -/
def Clock (G : Arena) (r : Board → Nat) : Prop :=
  ∀ x, (Losing G x →
    (∀ y, G.edge x y → r y < r x) ∧
    (r x = 0 ∨ ∃ y, G.edge x y ∧ r x = r y + 1)) ∧
    (¬ Losing G x →
    (∀ y, G.edge x y → Losing G y → r x ≤ r y + 1) ∧
    ∃ y, G.edge x y ∧ Losing G y ∧ r x = r y + 1)

theorem Clock.unique {G : Arena} {r q : Board → Nat} (hr : Clock G r) (hq : Clock G q)
    (x : Board) : r x = q x := by
  have ih : ∀ y, G.edge x y → r y = q y := fun y _ => hr.unique hq y
  by_cases h : Losing G x
  · obtain ⟨hr1,hr2⟩ := (hr x).1 h
    obtain ⟨hq1,hq2⟩ := (hq x).1 h
    have hle : r x ≤ q x := by
      rcases hr2 with h0 | ⟨y,hy,he⟩
      · omega
      · rw [he, ih y hy]; exact hq1 y hy
    rcases hq2 with h0 | ⟨y,hy,he⟩
    · omega
    · have := hr1 y hy
      rw [ih y hy] at this
      omega
  · obtain ⟨hr1,y,hy,ly,ry⟩ := (hr x).2 h
    obtain ⟨hq1,z,hz,lz,qz⟩ := (hq x).2 h
    have := hr1 z hz lz
    have := hq1 y hy ly
    rw [ih y hy] at ry
    have := ih z hz
    omega
termination_by x.sum
decreasing_by exact G.smaller (by assumption)

/-- A board is reduced when every stack meets the NIRB inequality. -/
def Reduced (k : Nat) (x : Board) := ∀ a ∈ x, k*a ≤ x.sum

def prune (k : Nat) (x : Board) := clip x (rank k x)

theorem prune_length (k : Nat) (x : Board) : (prune k x).length = x.length := by
  simp [prune, clip]

theorem prune_le (k : Nat) (x : Board) : (prune k x).sum ≤ x.sum := cap_le _ _

theorem prune_reduced (k : Nat) (x : Board) : Reduced k (prune k x) := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)) (fits_rank _ _)

theorem reduced_rank {k : Nat} (hk : 0 < k) {x : Board} (hx : Reduced k x) :
    rank k x = x.sum / k := by
  have hm : ∀ a ∈ x, a ≤ x.sum/k := by
    intro a ha
    rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm]
    exact hx a ha
  apply Nat.le_antisymm
  · rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm]
    exact Nat.le_trans (fits_rank _ _) (cap_le _ _)
  · rw [rank_iff hk, Fits, cap_full hm]
    have := Nat.div_add_mod x.sum k
    omega

theorem prune_fixed {k : Nat} (hk : 0 < k) (x : Board) : prune k x = x ↔ Reduced k x := by
  constructor
  · intro h; exact h ▸ prune_reduced k x
  · intro h
    rw [prune, reduced_rank hk h, clip]
    apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
    intro a ha
    apply Nat.min_eq_left
    rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm]
    exact h _ ha

theorem prune_rank {k : Nat} (hk : 0 < k) (x : Board) : rank k (prune k x) = rank k x := by
  apply Nat.le_antisymm
  · apply rank_compare hk
    intro t
    unfold prune
    generalize rank k x = m
    induction x with
    | nil => exact Nat.le_refl _
    | cons a x ih =>
      change cap (min a m :: clip x m) t ≤ _
      rw [cap_cons, cap_cons]; omega
  · rw [rank_iff hk, Fits, prune, cap_clip _ (Nat.le_refl _)]
    exact fits_rank _ _

theorem clip_clip (x : Board) {t u : Nat} (h : u ≤ t) : clip (clip x t) u = clip x u := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    change min (min a t) u :: clip (clip x t) u = min a u :: clip x u
    rw [ih, show min (min a t) u = min a u by omega]

theorem Drop.copy {x y x' : Board} {a m : Nat} (h : Drop x y a)
    (he : clip x (m+1) = clip x' (m+1)) :
    ∃ y', Drop x' y' a ∧ clip y m = clip y' m := by
  induction h generalizing x' with
  | empty =>
    cases x' with
    | nil => exact ⟨[],.empty,rfl⟩
    | cons => cases he
  | skip b _ ih =>
    cases x' with
    | nil => cases he
    | cons c x' =>
      simp only [clip, List.map_cons, List.cons.injEq] at he
      obtain ⟨y',hy,he'⟩ := ih he.2
      exact ⟨_, .skip c hy, by
        unfold clip at *
        rw [List.map_cons, List.map_cons, he', show min b m = min c m by omega]⟩
  | take b _ ih =>
    cases x' with
    | nil => cases he
    | cons c x' =>
      simp only [clip, List.map_cons, List.cons.injEq] at he
      cases c with
      | zero => omega
      | succ c =>
        obtain ⟨y',hy,he'⟩ := ih he.2
        exact ⟨_, .take c hy, by
          unfold clip at *
          rw [List.map_cons, List.map_cons, he', show min b m = min c m by omega]⟩

theorem prune_congr {k t : Nat} {x y : Board} (hk : 0 < k)
    (hx : rank k x ≤ t) (hy : rank k y ≤ t) (he : clip x t = clip y t) :
    prune k x = prune k y := by
  have he' : ∀ m, m ≤ t → clip x m = clip y m := by
    intro m hm
    rw [← clip_clip x hm, he, clip_clip y hm]
  have hr : rank k x = rank k y := by
    apply Nat.le_antisymm
    · rw [rank_iff hk, Fits, cap, ← he' _ hx]; exact fits_rank _ _
    · rw [rank_iff hk, Fits, cap, he' _ hy]; exact fits_rank _ _
  rw [prune, prune, hr, he' _ hy]

theorem Move.transport {k : Nat} {x y x' : Board} (h : Move k x y)
    (hk : 0 < k) (hr : rank k x = rank k x') (he : prune k x = prune k x') :
    ∃ y', Move k x' y' ∧ prune k y = prune k y' := by
  have h1 := h.rank_lt hk
  obtain ⟨a,ha,hd⟩ := h
  rw [prune, prune, ← hr] at he
  generalize hq : rank k x = q at he
  cases q with
  | zero => omega
  | succ q =>
    obtain ⟨y',hy',he'⟩ := hd.copy he
    have h' : Move k x' y' := ⟨a,ha,hy'⟩
    have := h'.rank_lt hk
    exact ⟨_,h',prune_congr hk (by omega) (by omega) he'⟩

def playable (k : Nat) (hk : 0 < k) : Arena where
  edge x z := ∃ y, Move k x y ∧ prune k y = z
  smaller := by
    rintro x z ⟨y,hy,rfl⟩
    exact Nat.lt_of_le_of_lt (prune_le k y) (hy.smaller hk)

theorem project_iff {k : Nat} (hk : 0 < k) (x z : Board) :
    (playable k hk).edge (prune k x) z ↔ ∃ y, Move k x y ∧ prune k y = z := by
  have hf := (prune_fixed hk _).mpr (prune_reduced k x)
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨v,hv,he⟩ := h.transport hk (prune_rank hk x) hf
    exact ⟨v,hv,he.symm⟩
  · rintro ⟨y,h,rfl⟩
    obtain ⟨v,hv,he⟩ := h.transport hk (prune_rank hk x).symm hf.symm
    exact ⟨v,hv,he.symm⟩

theorem losing_project {k : Nat} (hk : 0 < k) (x : Board) :
    Losing (playable k hk) (prune k x) ↔ Losing (play k hk) x := by
  rw [Losing]
  conv => rhs; rw [Losing]
  constructor
  · intro h y hy hly
    exact h _ ((project_iff hk x _).mpr ⟨y,hy,rfl⟩) ((losing_project hk y).mpr hly)
  · intro h z hz
    obtain ⟨y,hy,rfl⟩ := (project_iff hk x z).mp hz
    exact fun hly => h _ hy ((losing_project hk y).mp hly)
termination_by x.sum
decreasing_by
  · exact (play k hk).smaller hy
  · exact hy.smaller hk

end Threshold
