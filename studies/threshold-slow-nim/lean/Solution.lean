import Halves

/-! The two ranks determine the outcome, the entire interval of winning
    move sizes, and the remoteness under optimal play. -/
namespace Threshold
open Kind

def EqualRanks (k : Nat) (x : Board) := floorRank k x = ceilRank k x

def slack (k : Nat) (x : Board) :=
  cap (low x) (floorRank k x) - k * floorRank k x

def pivot (k : Nat) (x : Board) :=
  cap (high x) (floorRank k x+1) - k * floorRank k x

theorem cut_data {k : Nat} (hk : 0 < k) (x : Board) :
    let m := floorRank k x
    cap (low x) m = k*m + slack k x ∧
    cap (high x) (m+1) = k*m + pivot k x ∧
    pivot k x = slack k x + count m free x + count m gain x ∧
    slack k x + count m free x < k := by
  let m := floorRank k x
  have hm : rank k (low x) = m := rfl
  obtain ⟨h1,h2⟩ := (rank_eq hk _).mp hm
  rw [Nat.mul_succ] at h2
  have := count_caps m x
  change cap (low x) m = _ ∧ _
  unfold pivot slack
  unfold m at *
  omega

theorem equal_iff {k : Nat} (hk : 0 < k) (x : Board) :
    EqualRanks k x ↔ pivot k x < k := by
  have hd := cut_data hk x
  have ho := rank_order hk x
  have hl := rank_lt (t := floorRank k x+1) hk (high x)
  rw [Nat.mul_succ] at hl
  change ceilRank k x < _ ↔ _ at hl
  unfold EqualRanks
  omega

theorem move_test {k : Nat} (hk : 0 < k) {x y : Board} (h : Move k x y) :
    EqualRanks k y ↔
      k * floorRank k x ≤ cap (low y) (floorRank k x) ∧
      cap (high y) (floorRank k x+1) < k * (floorRank k x+1) := by
  have := h.interlace hk
  rw [← show floorRank k x ≤ floorRank k y ↔ k * floorRank k x ≤ cap (low y) (floorRank k x) from rank_iff hk (low y),
    ← rank_lt hk]
  change floorRank k y = ceilRank k y ↔ floorRank k x ≤ floorRank k y ∧
    ceilRank k y < floorRank k x+1
  omega

theorem move_effect {k : Nat} (hk : 0 < k) {x y : Board} {g e : Nat} (h : Move k x y)
    (hd : Effect (floorRank k x) x y g e) :
    EqualRanks k y ↔ e ≤ slack k x ∧ pivot k x < k+g := by
  have := cut_data hk x
  rw [move_test hk h, Nat.mul_succ]
  unfold Effect at hd
  omega

/-- Exact interval for a winning cardinality a, including all endpoints.
    The conjunction is empty at losing boards. -/
theorem winning_size {k : Nat} (hk : 0 < k) (x : Board) (a : Nat) :
    (∃ y, k ≤ a ∧ Drop x y a ∧ EqualRanks k y) ↔
    k ≤ a ∧ a ≤ tall x 0 ∧ a ≤ pivot k x ∧ pivot k x < a+k := by
  let m := floorRank k x
  have hdata := cut_data hk x
  constructor
  · rintro ⟨y,ha,hd,hy⟩
    obtain ⟨g,f,e,hg,hf,_,he,hc⟩ := hd.account m
    have hw := (move_effect hk ⟨a,ha,hd⟩ hc).mp hy
    unfold m at *
    exact ⟨ha,hd.bound,by omega,by omega⟩
  · rintro ⟨ha,hs,ht,hp⟩
    let g := min a (count m gain x)
    let f := min (a-g) (count m free x)
    let e := a-g-f
    have htot := count_total m x
    have he : e ≤ count m cost x := by unfold e f g; omega
    obtain ⟨y,hd,hc⟩ := select (Nat.min_le_right a _) (Nat.min_le_right (a-g) _) he
    have hsum : g+f+e = a := by unfold e f g; omega
    change Drop x y (g+f+e) at hd
    rw [hsum] at hd
    refine ⟨y,ha,hd,(move_effect hk ⟨a,ha,hd⟩ hc).mpr ?_⟩
    unfold e f g m
    omega

theorem move_to_equal {k : Nat} (hk : 0 < k) {x : Board} (h : ¬ EqualRanks k x) :
    ∃ y, Move k x y ∧ EqualRanks k y := by
  have ht : ¬ pivot k x < k := fun hp => h ((equal_iff hk x).mpr hp)
  have hs : k ≤ tall x 0 := by
    have ho := rank_order hk x
    unfold EqualRanks at h
    have hp : 1 ≤ rank k (high x) := by change 1 ≤ ceilRank k x; omega
    rw [rank_iff hk, Fits, Nat.mul_one, cap_succ, cap_zero, Nat.zero_add] at hp
    have he : tall (high x) 0 = tall x 0 := by
      clear hp h ho ht
      induction x with
      | nil => rfl
      | cons a x ih =>
        change tall ((a+1)/2::high x) 0 = _
        rw [tall,tall,ih]; split <;> split <;> omega
    rwa [he] at hp
  have := cut_data hk x
  have := count_total (floorRank k x) x
  obtain ⟨y,ha,hd,hy⟩ := (winning_size hk x (min (tall x 0) (pivot k x))).mpr (by omega)
  exact ⟨y,⟨_,ha,hd⟩,hy⟩

theorem equal_kernel {k : Nat} (hk : 0 < k) : Kernel (play k hk) (EqualRanks k) := by
  intro x
  constructor
  · intro hx y h hy
    have := Move.interlace hk h
    unfold EqualRanks at *
    omega
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨y,hy,he⟩ := move_to_equal hk hn
    exact h y hy he

theorem losing_iff {k : Nat} (hk : 0 < k) (x : Board) :
    Losing (play k hk) x ↔ floorRank k x = ceilRank k x := (equal_kernel hk).correct x

theorem winning_sizes {k : Nat} (hk : 0 < k) (x : Board) (a : Nat) :
    (∃ y, k ≤ a ∧ Drop x y a ∧ Losing (play k hk) y) ↔
    k ≤ a ∧ a ≤ tall x 0 ∧ a ≤ pivot k x ∧ pivot k x < a+k := by
  simp only [losing_iff hk]
  exact winning_size hk x a

/-- A move on the lower half board can be played on the actual board,
    with no greater loss of lower half capacity. -/
theorem lift_low {x z : Board} {a : Nat} (h : Drop (low x) z a) (t : Nat) :
    ∃ y, Drop x y a ∧ cap z t ≤ cap (low y) t := by
  induction x generalizing z a with
  | nil =>
    cases h
    exact ⟨[], .empty, Nat.le_refl _⟩
  | cons v x ih =>
    change Drop (v/2 :: low x) z a at h
    generalize he : v/2 = u at h
    cases h with
    | skip _ hd =>
      obtain ⟨y,hy,hc⟩ := ih hd
      refine ⟨_,hy.skip v,?_⟩
      change _ ≤ cap (v/2 :: low y) t
      rw [cap_cons,cap_cons]; omega
    | take _ hd =>
      obtain ⟨y,hy,hc⟩ := ih hd
      cases v with
      | zero => omega
      | succ v =>
        refine ⟨_,hy.take v,?_⟩
        change _ ≤ cap (v/2 :: low y) t
        rw [cap_cons,cap_cons]; omega

theorem delay_move {k m : Nat} (hk : 0 < k) {x : Board} (hx : floorRank k x = m+1) :
    ∃ y, Move k x y ∧ m ≤ floorRank k y := by
  have hh := fits_rank k (low x)
  change Fits k (low x) (floorRank k x) at hh
  rw [hx] at hh
  obtain ⟨z,hz,hf⟩ := hh.first
  obtain ⟨y,hy,hc⟩ := lift_low hz m
  exact ⟨_,⟨k,Nat.le_refl _,hy⟩,(rank_iff hk _).mpr (Nat.le_trans hf hc)⟩

def remote (k : Nat) (x : Board) :=
  2 * floorRank k x + if floorRank k x = ceilRank k x then 0 else 1

theorem winning_speed {k : Nat} (hk : 0 < k) {x y : Board} (h : Move k x y)
    (hy : Losing (play k hk) y) : remote k x = remote k y + 1 := by
  have := h.interlace hk
  rw [losing_iff hk] at hy
  unfold remote
  split <;> omega

theorem clock_correct {k : Nat} (hk : 0 < k) : Clock (play k hk) (remote k) := by
  intro x
  constructor
  · intro h
    rw [losing_iff hk] at h
    constructor
    · intro y hy
      have := Move.interlace hk hy
      unfold remote
      split <;> omega
    · cases he : floorRank k x with
      | zero => left; rw [remote, ite_eq_left h, he]
      | succ m =>
        obtain ⟨y,hy,hf⟩ := delay_move hk he
        have := hy.interlace hk
        exact Or.inr ⟨y,hy,by unfold remote; split <;> split <;> omega⟩
  · intro h
    rw [losing_iff hk] at h
    obtain ⟨y,hy,he⟩ := move_to_equal hk h
    have hl := (losing_iff hk y).mpr he
    exact ⟨fun _ h' hl' => Nat.le_of_eq (winning_speed hk h' hl'),
      y,hy,hl,winning_speed hk hy hl⟩

end Threshold
