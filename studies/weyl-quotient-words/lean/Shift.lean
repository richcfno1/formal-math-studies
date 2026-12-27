import Scan
import Mathlib.Algebra.Module.Pi


/-! A concrete module with a basis vector at each natural position.
Additional walls occur at multiples of N so the commutator survives. -/
namespace WeylWalk

noncomputable section
open Step

abbrev Tape (K : Type) := ℕ → K

variable (K : Type) [Field K]

def basis (n : ℕ) : Tape K := fun i => if i = n then 1 else 0

def raise (N : ℕ) : Module.End K (Tape K) where
  toFun f
    | 0 => 0
    | n+1 => if N ∣ n+1 then 0 else f n
  map_add' f g := by
    funext i; cases i <;> simp; split <;> simp
  map_smul' a f := by
    funext i; cases i <;> simp

def lower : Module.End K (Tape K) where
  toFun f n := ((n+1 : ℕ) : K) * f (n+1)
  map_add' f g := by funext i; simp [mul_add]
  map_smul' a f := by funext i; simp [mul_left_comm]

variable {p N : ℕ}

theorem raise_zero (N : ℕ) (f : Tape K) : raise K N f 0 = 0 := rfl

theorem raise_apply (N : ℕ) (f : Tape K) (n : ℕ) :
    raise K N f (n+1) = if N ∣ n+1 then 0 else f n := rfl

theorem lower_apply (f : Tape K) (n : ℕ) :
    lower K f n = ((n+1 : ℕ) : K) * f (n+1) := rfl

theorem hit_basis (N : ℕ) (s : Step) (i : ℕ) :
    (operator (raise K N) (lower K) s) (basis K i) =
      (weight N s i : K) • basis K (next s i) := by
  funext j
  cases s with
  | U =>
    cases j with
    | zero => simp [operator,raise_zero,basis,next]
    | succ j =>
      by_cases he : j = i
      · subst j
        by_cases h : N ∣ i+1 <;> simp [operator,raise_apply,basis,next,weight,h]
      · simp [operator,raise_apply,basis,next,he]
  | D =>
    cases i with
    | zero => simp [operator,lower_apply,basis,weight]
    | succ i =>
      by_cases he : j = i
      · subst j; simp [operator,lower_apply,basis,next,weight]
      · simp [operator,lower_apply,basis,next,he]

theorem word_basis (N : ℕ) (w : Word) (i : ℕ) :
    act (raise K N) (lower K) w (basis K i) = (gain N w i : K) • basis K (target w i) := by
  induction w generalizing i with
  | nil => simp [act, gain, target]
  | cons s w ih =>
    rw [act,mul_apply_eq_comp,hit_basis,map_smul,ih,gain,target,Nat.cast_mul,mul_smul]

theorem raise_kills (N n i : ℕ) (f : Tape K) (hi : i % N < n) :
    (raise K N ^ n) f i = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    cases i with
    | zero => rfl
    | succ i =>
      rw [raise_apply]
      split
      · rfl
      rename_i h
      have hh : (i+1) % N ≠ 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
      by_cases hn : N = 0
      · subst N; simp at hi; exact ih i (by simpa using hi)
      have hl := Nat.mod_lt i (Nat.pos_of_ne_zero hn)
      have he : i%N + 1 < N := by
        by_contra! hy
        rw [← Nat.mod_add_mod,show i%N+1=N by omega,Nat.mod_self] at hh
        contradiction
      rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt he] at hi
      exact ih i (by omega)

theorem raise_nil (h : N ≠ 0) : raise K N ^ N = 0 := by
  ext f i
  exact raise_kills K N N i f (Nat.mod_lt _ (Nat.pos_of_ne_zero h))

variable [CharP K p]

theorem lower_kills (n i : ℕ) (f : Tape K) (hi : p ≤ i % p + n) (hp : 0 < p) :
    (lower K ^ n) f i = 0 := by
  induction n generalizing i with
  | zero => have := Nat.mod_lt i hp; omega
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,lower_apply]
    have hl := Nat.mod_lt i hp
    rcases (show i%p+1 ≤ p by omega).eq_or_lt with he|he
    · rw [(CharP.cast_eq_zero_iff K p _).mpr (Nat.dvd_of_mod_eq_zero (by
        rw [← Nat.mod_add_mod,he,Nat.mod_self])),zero_mul]
    · rw [ih _ (by rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt he]; omega),mul_zero]

theorem lower_nil (hp : 0 < p) : lower K ^ p = 0 := by
  ext f i
  exact lower_kills K p i f (by omega) hp

theorem commute_shift (h : p ∣ N) :
    lower K * raise K N = raise K N * lower K + 1 := by
  have mul (i : ℕ) (a : K) : (i : K) * (if N ∣ i then 0 else a) = i * a := by
    split
    · rename_i hd
      rw [(CharP.cast_eq_zero_iff K p _).mpr (h.trans hd),zero_mul,zero_mul]
    · rfl
  ext f i
  rw [mul_apply_eq_comp,lower_apply,raise_apply,mul,LinearMap.add_apply,Pi.add_apply,
    mul_apply_eq_comp,one_apply_eq_self,Nat.cast_add_one,add_mul,one_mul]
  congr 1
  cases i with
  | zero => simp [raise_zero]
  | succ i =>
    rw [raise_apply,lower_apply]
    split
    · rename_i hd
      rw [(CharP.cast_eq_zero_iff K p _).mpr (h.trans hd),zero_mul]
    · rfl

theorem necessary {w v : Word} (hp : 0 < p) (h : p ∣ N) (e : Same K N p w v) :
    Tests p N w v := by
  intro i _
  have hu := e _ (raise K N) (lower K) (commute_shift K h) (raise_nil K) (fun _ => lower_nil K hp)
  have hj := DFunLike.congr_fun hu (basis K i)
  rw [word_basis,word_basis] at hj
  have h1 := congrFun hj (target w i)
  have h2 := congrFun hj (target v i)
  by_cases ht : target w i = target v i
  · simp [basis,ht] at h1
    exact ⟨(CharP.natCast_eq_natCast K p).mp h1,fun _ => ht⟩
  simp [basis, ht, Ne.symm ht] at h1 h2
  apply agree_dead
  · exact not_not.mpr ((CharP.cast_eq_zero_iff K p _).mp h1)
  · exact not_not.mpr ((CharP.cast_eq_zero_iff K p _).mp h2.symm)

end
end WeylWalk
