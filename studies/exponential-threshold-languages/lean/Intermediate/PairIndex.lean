import Intermediate.Sheet

/-!
Two lists of offsets are paired by walking simultaneously around two
coprime periods w and w+1. A single bit mask then tests all pairs. Each
plane is indexed by one parent slot, before the child blocks are read.
-/
namespace Variable
open Uniform

def blow (width z : Nat) : Nat → Nat
  | 0 => z &&& low width
  | k+1 =>
    let b := blow width z k
    b ||| (b <<< (2^k*width))

theorem blow_bit {w i : Nat} (z k : Nat) (hi : i < 2^k*w) :
    (blow w z k).testBit i = z.testBit (i%w) := by
  have radius (n k : Nat) (h : 2^k*w ≤ n) : (blow w z k).testBit n = false := by
    induction k generalizing n with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at h
      simp [blow,Nat.testBit_and,bit_low,Nat.not_lt.mpr h]
    | succ k ih =>
      rw [Nat.pow_succ,Nat.mul_right_comm] at h
      rw [blow,Nat.testBit_or,Nat.testBit_shiftLeft,ih _ (by omega),
          ih (n-2^k*w) (by omega)]
      simp
  induction k generalizing i with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at hi
    simp [blow,Nat.testBit_and,bit_low,hi,Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at hi
    rw [blow,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases h : i < 2^k*w
    · rw [ih h]; simp [Nat.not_le.mpr h]
    · have h' : i-2^k*w < 2^k*w := by omega
      have rem : (i-2^k*w)%w = i%w := by
        have eq := Nat.add_mul_mod_self_right (i-2^k*w) (2^k) w
        rw [Nat.sub_add_cancel (by omega)] at eq
        exact eq.symm
      rw [radius _ _ (by omega),ih h',rem]
      simp [show 2^k*w ≤ i by omega]

theorem pair_index {w x y : Nat} (hx : x < w) (hy : y < w+1) :
    ∃ i, i < (w+1)*w ∧ i%w=x ∧ i%(w+1)=y := by
  let k := if y ≤ x then x-y else (w+1+x)-y
  have hk : k ≤ w := by unfold k; split <;> omega
  refine ⟨x+k*w,?_,by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx],?_⟩
  · rw [Nat.succ_mul]
    have := Nat.mul_le_mul_right w hk
    omega
  by_cases h : y ≤ x
  · have e : x+k*w = y+k*(w+1) := by
      rw [Nat.mul_succ]
      unfold k
      rw [ite_eq_left h]
      omega
    rw [e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hy]
  · have e : x+k*w+(w+1) = y+k*(w+1) := by
      rw [Nat.mul_succ]
      unfold k
      rw [ite_eq_right h]
      omega
    rw [← Nat.add_mod_right (x+k*w) (w+1),e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hy]

def unionMask (n : Nat) (f : Nat → Nat) := ((List.range n).map f).foldr (· ||| ·) 0

theorem union_hit {n j l : Nat} {f : Nat → Nat} (hj : j < n)
    (hit : (f j).testBit l = true) : (unionMask n f).testBit l = true := by
  have e : f j ∈ (List.range n).map f := List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  unfold unionMask
  generalize (List.range n).map f = xs at *
  induction xs with
  | nil => simp at e
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp e with he|he
    · exact Or.inl (he ▸ hit)
    exact Or.inr (ih he)

theorem spread_hit {i j k fuel z : Nat} (hj : j ≤ k) (hk : k < 2^fuel)
    (hit : z.testBit (i+j) = true) : (spread z k fuel).testBit i = true := by
  induction fuel generalizing k i j with
  | zero =>
    have : j=0 := by simp at hk; omega
    simpa [spread,this] using hit
  | succ fuel ih =>
    rw [spread]
    split
    · have : j=0 := by omega
      simpa [this] using hit
    rw [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
    rw [Nat.pow_succ] at hk
    by_cases low : j ≤ k/2
    · exact Or.inl (ih low (by omega) hit)
    · right
      apply ih (j := j-(k-k/2)) (by omega) (by omega)
      rwa [show k-k/2+i+(j-(k-k/2)) = i+j by omega]

def runMask (z k : Nat) : Nat → Nat
  | 0 => z
  | f+1 =>
    if k = 0 then z else
      let t := runMask z (k/2) f
      t &&& (t >>> (k-k/2))

theorem run_hit {z : Nat} (i k f : Nat)
    (all : ∀ j, j ≤ k → z.testBit (i+j) = true) :
    (runMask z k f).testBit i = true := by
  induction f generalizing i k with
  | zero => exact all 0 (by omega)
  | succ f ih =>
    rw [runMask]
    split
    · exact all 0 (by omega)
    rw [Nat.testBit_and,Nat.testBit_shiftRight,
      ih i _ (fun j hj => all j (by omega)),
      ih (k-k/2+i) _ (fun j hj => by
        rw [show k-k/2+i+j = i+(k-k/2+j) by omega]; exact all _ (by omega))]
    rfl

end Variable
