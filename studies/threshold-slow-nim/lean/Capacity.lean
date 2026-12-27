import Init

/-!
  The entries of a board are labeled stack heights. Drop counts the
  selected coordinates, each of which loses exactly one token.
-/
namespace Threshold

abbrev Board := List Nat

inductive Drop : Board → Board → Nat → Prop
  | empty : Drop [] [] 0
  | skip {x y a} (h : Nat) : Drop x y a → Drop (h::x) (h::y) a
  | take {x y a} (h : Nat) : Drop x y a → Drop ((h+1)::x) (h::y) (a+1)

def Move (k : Nat) (x y : Board) : Prop := ∃ a, k ≤ a ∧ Drop x y a

theorem Drop.length {x y : Board} {a : Nat} (h : Drop x y a) : x.length = y.length := by
  induction h <;> simp_all

theorem Drop.mass {x y : Board} {a : Nat} (h : Drop x y a) : x.sum = y.sum + a := by
  induction h <;> simp only [List.sum_cons, List.sum_nil] <;> omega

theorem Drop.id (x : Board) : Drop x x 0 := by
  induction x with
  | nil => exact .empty
  | cons h x ih => exact .skip h ih

theorem Move.smaller {x y : Board} {k : Nat} (h : Move k x y) (hk : 0 < k) : y.sum < x.sum := by
  obtain ⟨a, ha, hd⟩ := h
  rw [hd.mass]; omega

/-- Count the stacks strictly above level t. -/
def tall : Board → Nat → Nat
  | [], _ => 0
  | h::x, t => (if t < h then 1 else 0) + tall x t

def clip (x : Board) (t : Nat) := x.map (fun h => min h t)

def cap (x : Board) (t : Nat) := (clip x t).sum

theorem cap_cons (h : Nat) (x : Board) (t : Nat) : cap (h::x) t = min h t + cap x t := by
  rw [cap, clip, List.map_cons, List.sum_cons]; rfl

theorem cap_zero (x : Board) : cap x 0 = 0 := by
  induction x with
  | nil => rfl
  | cons h x ih => rw [cap_cons, ih]; omega

theorem cap_le (x : Board) (t : Nat) : cap x t ≤ x.sum := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons h x ih => rw [cap_cons, List.sum_cons]; omega

theorem cap_succ (x : Board) (t : Nat) : cap x (t+1) = cap x t + tall x t := by
  induction x with
  | nil => rfl
  | cons h x ih => rw [cap_cons, cap_cons, ih, tall]; split <;> omega

theorem tall_le (x : Board) (t : Nat) : tall x t ≤ tall x 0 ∧ tall x 0 ≤ x.length := by
  induction x with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons h x ih =>
    rw [tall, tall, List.length_cons]
    split <;> split <;> omega

theorem cap_support (x : Board) (t : Nat) :
    tall x t * t ≤ cap x t ∧ cap x t ≤ tall x 0 * t := by
  induction x with
  | nil => simp [tall, cap, clip]
  | cons h x ih =>
    rw [cap_cons, tall, tall, Nat.add_mul, Nat.add_mul]
    split <;> split <;> simp only [Nat.zero_mul, Nat.one_mul] <;> omega

theorem cap_full {x : Board} {t : Nat} (h : ∀ v ∈ x, v ≤ t) : cap x t = x.sum := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [cap_cons, List.sum_cons, Nat.min_eq_left (h a List.mem_cons_self),
      ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

theorem cap_clip (x : Board) {s t : Nat} (hst : s ≤ t) : cap (clip x t) s = cap x s := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    change cap (min a t :: clip x t) s = _
    rw [cap_cons, cap_cons, ih]; omega

theorem Drop.bound {x y : Board} {a : Nat} (h : Drop x y a) : a ≤ tall x 0 := by
  induction h with
  | empty => exact Nat.le_refl _
  | skip _ _ ih => rw [tall]; omega
  | take _ _ ih => rw [tall, ite_eq_left (by omega)]; omega

theorem Drop.cap_le {x y : Board} {a : Nat} (h : Drop x y a) (t : Nat) :
    cap y t ≤ cap x t ∧ cap y t + a ≤ cap x (t+1) := by
  induction h with
  | empty => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | skip _ _ ih => rw [cap_cons, cap_cons, cap_cons]; omega
  | take _ _ ih => rw [cap_cons, cap_cons, cap_cons]; omega

/-- Selecting tall stacks first minimizes the loss below the cut. -/
theorem cheap_drop {x : Board} {a : Nat} (ha : a ≤ tall x 0) (t : Nat) :
    ∃ y, Drop x y a ∧ cap x t ≤ cap y t + (a - tall x t) := by
  induction x generalizing a with
  | nil =>
    rw [tall] at ha
    rw [show a = 0 by omega]
    exact ⟨[], .empty, by omega⟩
  | cons h x ih =>
    cases a with
    | zero => exact ⟨_, .id _, by omega⟩
    | succ a =>
      rw [tall] at ha
      by_cases ht : t < h
      · cases h with
        | zero => omega
        | succ h =>
          rw [ite_eq_left (by omega)] at ha
          obtain ⟨y,hy,hc⟩ := ih (show a ≤ tall x 0 by omega)
          exact ⟨_, .take h hy, by rw [cap_cons, cap_cons, tall, ite_eq_left ht]; omega⟩
      · by_cases htail : a+1 ≤ tall x 0
        · obtain ⟨y,hy,hc⟩ := ih htail
          exact ⟨_, .skip h hy, by rw [cap_cons, cap_cons, tall, ite_eq_right ht]; omega⟩
        · cases h with
          | zero => simp at ha; omega
          | succ h =>
            rw [ite_eq_left (by omega)] at ha
            obtain ⟨y,hy,hc⟩ := ih (show a ≤ tall x 0 by omega)
            have := tall_le x t
            exact ⟨_, .take h hy, by rw [cap_cons, cap_cons, tall, ite_eq_right ht]; omega⟩

def Fits (k : Nat) (x : Board) (t : Nat) := k*t ≤ cap x t

theorem fits_zero (k : Nat) (x : Board) : Fits k x 0 := by
  rw [Fits, Nat.mul_zero]; omega

theorem Fits.down {k t : Nat} {x : Board} (h : Fits k x (t+1)) : Fits k x t := by
  rw [Fits, Nat.mul_succ, cap_succ] at h
  unfold Fits
  by_cases ht : k ≤ tall x t
  · exact Nat.le_trans (Nat.mul_le_mul_right t ht) (cap_support x t).1
  · omega

theorem Fits.mono {k s t : Nat} {x : Board} (h : Fits k x t) (hst : s ≤ t) : Fits k x s := by
  induction t with
  | zero => rw [show s = 0 by omega]; exact h
  | succ t ih =>
    by_cases he : s = t+1
    · rw [he]; exact h
    · exact ih h.down (by omega)

theorem Fits.bound {k t : Nat} {x : Board} (h : Fits k x t) (hk : 0 < k) : t ≤ x.sum := by
  have := Nat.mul_le_mul_right t hk
  rw [Nat.one_mul] at this
  unfold Fits at h
  have := cap_le x t
  omega

theorem Fits.first {k t : Nat} {x : Board} (h : Fits k x (t+1)) :
    ∃ y, Drop x y k ∧ Fits k y t := by
  have hs : k ≤ tall x 0 :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans h (cap_support x (t+1)).2) (by omega)
  obtain ⟨y,hy,hc⟩ := cheap_drop hs t
  have hh := h.down
  rw [Fits, Nat.mul_succ, cap_succ] at h
  unfold Fits at hh
  exact ⟨y, hy, by unfold Fits; omega⟩

/-- A finite maximum with a certified upper search limit. -/
def search (k : Nat) (x : Board) : Nat → Nat
  | 0 => 0
  | t+1 => if k*(t+1) ≤ cap x (t+1) then t+1 else search k x t

def rank (k : Nat) (x : Board) := search k x x.sum

theorem search_spec (k : Nat) (x : Board) (b : Nat) :
    Fits k x (search k x b) ∧ ∀ t, t ≤ b → Fits k x t → t ≤ search k x b := by
  induction b with
  | zero =>
    rw [search]
    exact ⟨fits_zero _ _, fun t ht _ => ht⟩
  | succ b ih =>
    rw [search]
    split
    · rename_i h
      exact ⟨h, fun t ht _ => ht⟩
    · rename_i h
      refine ⟨ih.1, ?_⟩
      intro t ht hf
      by_cases he : t = b+1
      · subst t; exact False.elim (h hf)
      exact ih.2 t (by omega) hf

theorem fits_rank (k : Nat) (x : Board) : Fits k x (rank k x) := (search_spec k x _).1

theorem rank_iff {k t : Nat} (hk : 0 < k) (x : Board) : t ≤ rank k x ↔ Fits k x t :=
  ⟨fun h => (fits_rank k x).mono h, fun h => (search_spec k x _).2 _ (h.bound hk) h⟩

theorem rank_lt {k t : Nat} (hk : 0 < k) (x : Board) :
    rank k x < t ↔ cap x t < k*t := by
  rw [← Nat.not_le, rank_iff hk, Fits, Nat.not_le]

theorem rank_eq {k t : Nat} (hk : 0 < k) (x : Board) :
    rank k x = t ↔ k*t ≤ cap x t ∧ cap x (t+1) < k*(t+1) := by
  rw [← rank_lt hk, ← show t ≤ rank k x ↔ k*t ≤ cap x t from rank_iff hk x]
  omega

theorem rank_compare {k : Nat} {x y : Board} (hk : 0 < k)
    (h : ∀ t, cap x t ≤ cap y t) : rank k x ≤ rank k y :=
  (rank_iff hk _).mpr (Nat.le_trans (fits_rank k _) (h _))

theorem Move.rank_lt {k : Nat} {x y : Board} (h : Move k x y) (hk : 0 < k) :
    rank k y < rank k x := by
  obtain ⟨a, ha, hd⟩ := h
  change rank k y + 1 ≤ rank k x
  apply (rank_iff hk _).mpr
  rw [Fits, Nat.mul_succ]
  have : k*rank k y ≤ cap y (rank k y) := fits_rank k y
  have := (hd.cap_le (rank k y)).2
  omega

/-- Exact feasible path lengths, without requiring the path to be maximal. -/
inductive Path (k : Nat) : Board → Nat → Prop
  | stop (x : Board) : Path k x 0
  | next {x y t} : Move k x y → Path k y t → Path k x (t+1)

theorem path_iff {k t : Nat} {x : Board} (hk : 0 < k) : Path k x t ↔ t ≤ rank k x := by
  constructor
  · intro h
    induction h with
    | stop => omega
    | next h _ ih => have := h.rank_lt hk; omega
  · intro ht
    induction t generalizing x with
    | zero => exact .stop _
    | succ t ih =>
      obtain ⟨y,hy,hf⟩ := ((rank_iff hk _).mp ht).first
      exact .next ⟨k,Nat.le_refl _,hy⟩ (ih ((rank_iff hk _).mpr hf))

end Threshold
