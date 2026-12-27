import Language

/-!
Binomial moments over all translates. The variation in the order of the
dual recurrence is obtained by expanding the bivariate identity at z = 1.
-/

namespace Bonacci

def choose : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | j+1, m+1 => choose j (m+1) + choose j m

def partialSum (k : Nat) (b : Word) (m : Nat) : Nat → Series
  | 0 => scale (choose 0 m) (tower k b 0)
  | j+1 => plus (partialSum k b m j) (scale (choose (j+1) m) (tower k b (j+1)))

def moment (k : Nat) (b : Word) (m : Nat) : Series :=
  fun n => partialSum k b m n n

def source (k : Nat) (b : Word) : Nat → Series
  | 0 => plus (defect k b) (defect k (lift k b))
  | 1 => defect k (lift k b)
  | _+2 => fun _ => 0

def pascal (u : Nat → Series) : Nat → Series
  | 0 => u 0
  | m+1 => plus (u (m+1)) (u m)

theorem vanish_level {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ [])
    {n j : Nat} (h : n < j) : tower k b j n = 0 := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil b hb
  have hj : j*1 ≤ j*k := Nat.mul_le_mul_left j (by omega)
  apply occ_exclude (b := raised k b j) (x := x+j*k) (lift_mem.mpr ⟨x, hx, rfl⟩)
  intro he
  have := word_max k n _ he
  omega

theorem finite_sum {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ [])
    (m : Nat) {n j : Nat} (h : n ≤ j) : partialSum k b m j n = moment k b m n := by
  induction h with
  | refl => rfl
  | @step j h ih =>
    change n ≤ j at h
    rw [partialSum, plus, ih, scale, vanish_level hk hb (by omega)]
    simp

theorem conv_prefix {f g : Series} {n : Nat} (h : ∀ i, i ≤ n → f i = g i)
    (q : Series) : (q ⊛ f) n = (q ⊛ g) n := by
  induction n generalizing q with
  | zero => rw [conv_zero, conv_zero, h 0 (by omega)]
  | succ n ih =>
    rw [conv_left, conv_left, h (n+1) (by omega), ih (fun i hi => h i (by omega))]

theorem conv_sum (q f g : Series) (a : Int) :
    q ⊛ plus f (scale a g) = plus (q ⊛ f) (scale a (q ⊛ g)) := by
  rw [conv_comm, conv_plus, conv_scale, conv_comm f, conv_comm g]

theorem partial_identity {k : Nat} (hk : 2 ≤ k) {b : Word} (hl : Low k b) (m j : Nat) :
    D k ⊛ partialSum k b m (j+1) = plus (source k b m)
      (delay k (pascal (fun r => partialSum k b r j) m)) := by
  induction j with
  | zero =>
    rw [partialSum, partialSum, conv_sum, conv_comm (D k) (scale _ _), conv_scale,
      conv_comm (tower k b 0), bivariate hk hl 0, bivariate hk hl 1]
    funext n
    match m with
    | 0 => simp [choose, pascal, partialSum, plus, scale, source, seeds, previous, delay, Int.add_assoc]
    | 1 => simp [choose, pascal, partialSum, plus, scale, source, seeds, previous, delay]
    | m+2 => simp [choose, pascal, partialSum, plus, scale, source, seeds, previous, delay]
  | succ j ih =>
    rw [partialSum, conv_sum, ih, tower_step hk (low_ne hl)]
    funext n
    cases m with
    | zero =>
      simp only [plus, pascal, partialSum, scale, choose, delay]
      by_cases h : n < k <;> simp [h, Int.add_assoc]
    | succ m =>
      simp only [plus, pascal, partialSum, scale, choose, delay]
      by_cases h : n < k <;> simp [h, Int.add_mul] <;> omega

theorem moment_equation {k : Nat} (hk : 2 ≤ k) {b : Word} (hl : Low k b) (m : Nat) :
    D k ⊛ moment k b m = plus (source k b m) (delay k (pascal (moment k b) m)) := by
  funext n
  have hp : ∀ i, i ≤ n → partialSum k b m (n+1) i = moment k b m i :=
    fun i hi => finite_sum hk (low_ne hl) m (by omega)
  rw [← conv_prefix hp, partial_identity hk hl]
  cases m <;> simp [plus, delay, pascal, finite_sum hk (low_ne hl) _ (Nat.sub_le n k)]

theorem moment_zero {k : Nat} (hk : 2 ≤ k) {b : Word} (hl : Low k b) :
    D (k+1) ⊛ moment k b 0 = source k b 0 := by
  rw [D_next (by omega), conv_plus, conv_scale, conv_delay, conv_unit, moment_equation hk hl]
  funext n
  simp [pascal, plus, scale]
  omega

theorem moment_step {k : Nat} (hk : 2 ≤ k) {b : Word} (hl : Low k b) (m : Nat) :
    D (k+1) ⊛ moment k b (m+1) = plus (source k b (m+1)) (delay k (moment k b m)) := by
  rw [D_next (by omega), conv_plus, conv_scale, conv_delay, conv_unit, moment_equation hk hl,
    pascal, delay_plus]
  funext n
  unfold plus scale
  omega

theorem sum_develops (k : Nat) (b : Word) (n j : Nat) :
    partialSum k b 0 j n ≤ partialSum k b 0 (j+1) n := by
  have hp : 0 ≤ tower k b (j+1) n := occ_nonneg _ _
  rw [partialSum, plus, scale, choose, Int.one_mul]
  omega

theorem term_le (k : Nat) (b : Word) (n j : Nat) : tower k b j n ≤ partialSum k b 0 j n := by
  induction j with
  | zero => simp [partialSum, choose, scale]
  | succ j ih =>
    have hp : 0 ≤ tower k b j n := occ_nonneg _ _
    rw [partialSum, plus, scale, choose, Int.one_mul]
    omega

theorem source_poly {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ []) (m : Nat) :
    Poly (source k b m) := by
  match m with
  | 0 => exact poly_plus (defect_poly hk hb) (defect_poly hk (lift_ne k hb))
  | 1 => exact defect_poly hk (lift_ne k hb)
  | _+2 => exact ⟨0, fun _ _ => rfl⟩

theorem moment_top {k : Nat} (hk : 2 ≤ k) {b : Word} (hl : Low k b)
    (ha : ∃ j, Appears k (raised k b j)) (m : Nat) :
    Top (k+1) (moment k b m) (m+1) := by
  have hb := low_ne hl
  induction m with
  | zero =>
    apply top_base (by omega)
    · rw [moment_zero hk hl]; exact source_poly hk hb _
    · rw [moment_zero hk hl, source]
      intro n
      exact Int.add_nonneg (defect_nonneg hk b n) (defect_nonneg hk _ n)
    · obtain ⟨j, hj⟩ := ha
      obtain ⟨n, hn⟩ := (occurs_iff (raised_ne k _ hb)).mp hj
      have hne : tower k b j n ≠ 0 := hn
      have he : n ≥ j := Nat.le_of_not_lt (fun h => hne (vanish_level hk hb h))
      have ht : ∀ i, j ≤ i → tower k b j n ≤ partialSum k b 0 i n := by
        intro i hi
        induction hi with
        | refl => exact term_le k b n j
        | step _ ih => exact Int.le_trans ih (sum_develops k b n _)
      have := ht n he
      have hp : 0 ≤ tower k b j n := occ_nonneg _ _
      exact ⟨n, by unfold moment; omega⟩
  | succ m ih =>
    exact top_step (by omega) ih (source_poly hk hb _) (moment_step hk hl m)

end Bonacci
