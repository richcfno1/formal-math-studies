import Tiles

/-! # Concatenation with a finite or infinite control stream -/

noncomputable section
namespace Renewal

def encode (a : Mask) : Mask := fun i => tile (a (i/15)) (i%15)

def leaf : Mask := fun i => decide (i = 1 ∨ i = 2)

def sample (k : ℕ) (a : Mask) : Mask :=
  fun i => if i < 15*k then encode a i else leaf (i - 15*k)

def generate {k : ℕ} (a : Fin k → Bool) : Mask :=
  sample k (fun i => if h : i < k then a ⟨i,h⟩ else false)

theorem encode_read (a : Mask) (i : ℕ) : encode a (15*i+1) = a i := by
  rw [encode, Nat.mul_add_div (by decide), Nat.mul_add_mod_self_left]
  have he : 1/15 = (0:ℕ) := by decide
  rw [he,Nat.add_zero]
  cases a i <;> rfl

theorem encode_injective : Function.Injective encode := by
  intro a b h
  funext i
  exact (encode_read a i).symm.trans ((congrFun h _).trans (encode_read b i))

theorem generate_read {k : ℕ} (a : Fin k → Bool) (i : Fin k) :
    generate a (15*i.val+1) = a i := by
  unfold generate sample
  rw [ite_eq_left (show 15*i.val+1 < 15*k by omega), encode_read, dite_eq_left i.isLt]

theorem generate_injective (k : ℕ) : Function.Injective (generate (k := k)) := by
  intro a b h
  funext i
  exact (generate_read a i).symm.trans ((congrFun h _).trans (generate_read b i))

theorem encode_step (a : Mask) : encode a = join (a 0) (encode (rest a 1)) := by
  funext i
  by_cases hi : i < 15
  · simp [encode,join,hi,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]
  obtain ⟨j,rfl⟩ : ∃ j, i = j + 15 := ⟨i-15,by omega⟩
  simp [join,encode,Nat.add_div_right _ (by decide : 0 < 15),Nat.add_mod_right,
    rest,Nat.add_comm 1]

theorem sample_zero (a : Mask) : sample 0 a = leaf := by funext i; simp [sample]

theorem sample_step (k : ℕ) (a : Mask) :
    sample (k+1) a = join (a 0) (sample k (rest a 1)) := by
  funext i
  unfold sample
  rw [encode_step a]
  by_cases hi : i < 15
  · simp [join,hi,show i < 15*(k+1) by omega]
  have he : i < 15*(k+1) ↔ i-15 < 15*k := by omega
  simp only [join, ite_eq_right hi, he,
    show i-15*(k+1) = i-15-15*k by omega]

theorem sample_last (k : ℕ) (a : Mask) :
    sample k a (15*k+2) = true ∧ ∀ i ≥ 15*k+3, sample k a i = false := by
  constructor
  · simp [sample,leaf]
  intro i hi
  simp [sample,leaf,show ¬i < 15*k by omega, show i-15*k ≠ 1 by omega,
    show i-15*k ≠ 2 by omega]

theorem encode_unbounded (a : Mask) (n : ℕ) : ∃ i ≥ n, encode a i = true := by
  refine ⟨15*n+5, by omega, ?_⟩
  rw [encode, Nat.mul_add_div (by decide), Nat.mul_add_mod_self_left,
    show 5/15 = (0:ℕ) by decide, Nat.add_zero]
  cases a n <;> rfl

def sizeTo (a : Mask) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if a i then 1 else 0

theorem sample_size (k : ℕ) (a : Mask) : sizeTo (sample k a) (15*k+3) = 5*k+2 := by
  induction k generalizing a with
  | zero => rw [sample_zero]; decide
  | succ k ih =>
    rw [sample_step, show 15*(k+1)+3 = 15 + (15*k+3) by omega, sizeTo,
      Finset.sum_range_add]
    have h15 (e : Bool) (b : Mask) : sizeTo (join e b) 15 = 5 := by
      have hb : sizeTo (join e b) 15 = sizeTo (tile e) 15 := by
        exact Finset.sum_congr rfl fun i hi => by rw [join, ite_eq_left (Finset.mem_range.mp hi)]
      rw [hb]
      cases e <;> decide
    have he (e : Bool) (b : Mask) (j : ℕ) : join e b (15+j) = b j := by
      simp [join]
    simp only [he]
    rw [← sizeTo, ← sizeTo, h15, ih]
    omega

end Renewal
