import Std

namespace Super

/-- Only positions 0 through n-1 of a sequence of length n are used. -/
abbrev Seq := Nat → Nat

def Distinct (w : Seq) (n : Nat) : Prop :=
  ∀ i j, i < n → j < n → w i = w j → i = j

def Perm (w : Seq) (n : Nat) : Prop := Distinct w n ∧ ∀ i, i < n → w i < n

def cmp (w : Seq) (i j : Nat) : Bool := w i < w j

def Same (u v : Seq) (n : Nat) : Prop :=
  ∀ i j, i < n → j < n → cmp u i j = cmp v i j

/-- Two adjacent intervals of width p with the same relative order. -/
def Sq (w : Seq) (s p : Nat) : Prop :=
  ∀ a b, a < p → b < p → cmp w (s+a) (s+b) = cmp w (s+p+a) (s+p+b)

def Free (w : Seq) (n : Nat) : Prop :=
  ∀ s p, 2 ≤ p → s+2*p ≤ n → ¬Sq w s p

def shift (r i : Nat) := if i < r then i else i+1

/-- Deletion of position r in q gives the pattern of w. -/
def Extension (w q : Seq) (n r : Nat) : Prop :=
  Distinct q (n+1) ∧ Same w (fun i => q (shift r i)) n

def SCrucial (w : Seq) (n : Nat) : Prop :=
  Free w n ∧ ∀ r, r ≤ n → ∀ q, Extension w q n r → ¬Free q (n+1)

def Journal : Prop := ∀ N : Nat, ∃ n, N < n ∧ ∃ w, Perm w n ∧ SCrucial w n

def rank (w : Seq) (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rank w x n + if w n < x then 1 else 0

def norm (w : Seq) (n : Nat) (i : Nat) := rank w (w i) n

variable {w u v q : Seq} {n i j x y s p r : Nat}

theorem rank_le (w : Seq) (x n : Nat) : rank w x n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [rank]; split <;> omega

theorem rank_lt (h : i < n) : rank w (w i) n < n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rank]
    by_cases e : i = n
    · subst i
      simpa using Nat.lt_succ_of_le (rank_le w (w n) n)
    · have := ih (by omega)
      split <;> omega

theorem rank_mono (w : Seq) (n : Nat) (h : x ≤ y) : rank w x n ≤ rank w y n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [rank, rank]; split <;> split <;> omega

theorem rank_strict (hi : i < n) (h : w i < y) : rank w (w i) n < rank w y n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rank, rank]
    by_cases e : i = n
    · subst i
      have := rank_mono w n (Nat.le_of_lt h)
      simp [h]; omega
    · have := ih (by omega)
      split <;> split <;> omega

theorem norm_same (w : Seq) (n : Nat) : Same w (norm w n) n := by
  intro i j hi hj
  unfold cmp norm
  by_cases e : w i < w j
  · simp [e, rank_strict hi e]
  · have := rank_mono w n (show w j ≤ w i by omega)
    simp [e, show ¬rank w (w i) n < rank w (w j) n by omega]

theorem norm_perm (h : Distinct w n) : Perm (norm w n) n := by
  refine ⟨?_,fun _ hi => rank_lt hi⟩
  intro i j hi hj he
  unfold norm at he
  apply h i j hi hj
  by_cases a : w i < w j
  · have := rank_strict hi a; omega
  by_cases b : w j < w i
  · have := rank_strict hj b; omega
  omega

theorem Same.free (h : Same u v n) (g : Free u n) : Free v n := by
  intro s p hp hl e
  apply g _ _ hp hl
  intro a b ha hb
  rw [h _ _ (by omega) (by omega), h _ _ (by omega) (by omega), e _ _ ha hb]

theorem Same.crucial (h : Same u v n) (g : SCrucial u n) : SCrucial v n := by
  refine ⟨h.free g.1, ?_⟩
  rintro i hi q ⟨hd,hq⟩
  exact g.2 _ hi q ⟨hd, fun a b ha hb => (h a b ha hb).trans (hq a b ha hb)⟩

def up (w : Seq) (i : Nat) := cmp w i (i+1)

def Zig (w : Seq) (n : Nat) := ∀ i, i+3 < n → up w i ≠ up w (i+2)

theorem small_zig (h : ∀ i, i+4 ≤ n → ¬Sq w i 2) (hd : Distinct w n) : Zig w n := by
  intro i hi e
  apply h i (by omega)
  intro a b ha hb
  by_cases ab : a = b
  · subst b; simp [cmp]
  · by_cases g : a = 0
    · have : b = 1 := by omega
      subst a b; exact e
    · have : b = 0 := by omega
      have : a = 1 := by omega
      subst a b
      unfold up cmp at e
      unfold cmp
      simp only [Nat.add_zero]
      have l := mt (hd i (i+1) (by omega) (by omega)) (by omega)
      have r := mt (hd (i+2) (i+2+1) (by omega) (by omega)) (by omega)
      by_cases t : w i < w (i+1)
      · have t' : w (i+2) < w (i+2+1) := of_decide_eq_true (e.symm.trans (decide_eq_true t))
        simp [show ¬ w (i+1) < w i by omega, show ¬w (i+2+1) < w (i+2) by omega]
      · have t' : ¬w (i+2) < w (i+2+1) := fun g =>
          t (of_decide_eq_true (e.trans (decide_eq_true g)))
        simp [show w (i+1) < w i by omega, show w (i+2+1) < w (i+2) by omega]

theorem Free.zig (h : Free w n) (hd : Distinct w n) : Zig w n :=
  small_zig (fun i hi => h i 2 (by decide) (by omega)) hd

end Super
