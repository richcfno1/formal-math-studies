import Game

namespace PassThreshold
noncomputable section
open scoped Classical

variable {m n a b t : ℕ} {X Y : List ℕ} {p q : Bool}

theorem zero_nil (X : List ℕ) (h : X.length = 0) : X = [] := by
  cases X <;> simp_all

theorem one_pile (hm : 0 < m) : Valid 1 m ↔ 1 < m := by
  rw [criterion hm]
  constructor
  · intro h
    have := (h 0 [] rfl rfl).1
    simp at this
    omega
  · intro h a Z e u
    rw [zero_nil Z (by omega)] at *
    simp [nim] at u
    simp [u]
    omega

theorem two_piles (hm : 0 < m) :
    Valid 2 m ↔ m % 4 = 0 ∨ m % 4 = 3 := by
  rw [criterion hm]
  constructor
  · intro h
    have f := h (m/2) [m/2] rfl (by simp [nim])
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at f
    omega
  · intro h a Z e u
    cases Z with
    | nil => simp at e
    | cons b R =>
      simp only [List.length_cons] at e
      rw [zero_nil R (by omega)] at *
      simp [nim] at u
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
      omega

theorem three_piles (hm : 0 < m) : Valid 3 m ↔ m % 4 = 0 := by
  rw [criterion hm]
  constructor
  · intro h
    have f := h 0 [m/2,m/2] rfl (by simp [nim])
    have g := h (m/2) [m/2,0] rfl (by simp [nim])
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at f g
    omega
  · intro h a Z e u
    cases Z with
    | nil => simp at e
    | cons b R =>
      cases R with
      | nil => simp at e
      | cons c S =>
        simp only [List.length_cons] at e
        rw [zero_nil S (by omega)] at *
        simp [nim] at u
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
        have p := parity b c
        have q := parity (b / 2) (c / 2)
        rw [← Nat.xor_div_two] at q
        omega

theorem zeros (k : ℕ) : (List.replicate k 0 : List ℕ).sum = 0 ∧
    nim (List.replicate k 0) = 0 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp [List.replicate_succ, nim, ih]

theorem many_piles (hn : 4 ≤ n) (hm : 0 < m) : ¬ Valid n m := by
  rw [criterion hm]
  intro h
  let Z := List.replicate (n - 4) (0 : ℕ)
  have sz : Z.sum = 0 := (zeros _).1
  have nz : nim Z = 0 := (zeros _).2
  have d : Z.length + 3 + 1 = n := by simp only [Z, List.length_replicate]; omega
  have f := h 0 (m/2 :: m/2 :: 0 :: Z) d (by simp [nim, nz])
  have g := h 1 (1 :: (m/2-1) :: (m/2-1) :: Z) d (by simp [nim, nz])
  simp only [List.sum_cons, sz] at f g
  omega

theorem classification (hn : 0 < n) (hm : 0 < m) : Valid n m ↔
    (n = 1 ∧ 1 < m) ∨
    (n = 2 ∧ (m % 4 = 0 ∨ m % 4 = 3)) ∨
    (n = 3 ∧ m % 4 = 0) := by
  by_cases e : n = 1
  · simp [e, one_pile hm]
  by_cases f : n = 2
  · simp [f, two_piles hm]
  by_cases g : n = 3
  · simp [g, three_piles hm]
  have h : 4 ≤ n := by omega
  simp [e, f, g, many_piles h hm]

/-- Miyadera and Manabe, INTEGERS 23 (2023), #G3, p.15, Conjecture 1. -/
theorem conjecture_one (k x y z : ℕ) (hk : 0 < k) (p : Bool) :
    P (4*k) [x,y,z] p ↔
      (p = false ∧ x ^^^ y ^^^ z = 0) ∨
      (p = true ∧ x+y+z < 4*k ∧ x ^^^ y ^^^ z = 0) ∨
      (p = true ∧ 4*k ≤ x+y+z ∧ x ^^^ y ^^^ z = 1) := by
  have v : Valid 3 (4*k) := (three_piles (by omega)).mpr (by omega)
  rw [v _ rfl]
  simp [Predict, nim, Nat.xor_assoc, Nat.add_assoc]

/-- If "natural" were read as including zero while retaining terminal play,
the predicted active set misses the empty position. -/
theorem zero_cutoff (n : ℕ) : ¬ Valid n 0 := by
  intro h
  let Z := List.replicate n (0 : ℕ)
  have z : Z.sum = 0 := (zeros _).1
  have u : nim Z = 0 := (zeros _).2
  have hp : P 0 Z true := by
    rw [P_iff]
    intro Y q v _
    rcases v with ⟨c, _⟩ | ⟨_, _, _, _, pos⟩
    · have := c.sum_lt
      omega
    · omega
  have := (h Z (by simp [Z]) true).mp hp
  simp [Predict, u] at this

end
end PassThreshold
