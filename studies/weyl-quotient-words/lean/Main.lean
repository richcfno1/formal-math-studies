import Sampling

/-!
# Equality of words in three quotients of the Weyl algebra

The words in this file are read in action order, rightmost factor first.
The nilpotence orders A and B refer to U and D respectively.
-/

namespace WeylWalk
open Step

variable (K : Type) [Field K] {p : ℕ}

theorem classify [CharP K p] (hp : p.Prime) (w v : Word) :
    (image K p 0 w = image K p 0 v ↔ Tests p 0 (dual w) (dual v)) ∧
    (image K 0 p w = image K 0 p v ↔ Tests p 0 w v) ∧
    (image K p p w = image K p p v ↔ Tests p p w v) :=
  ⟨dual_tests K p 0 hp.pos (dvd_zero p) w v, word_tests K p 0 hp.pos (dvd_zero p) w v,
    word_tests K p p hp.pos (dvd_refl p) w v⟩

theorem supported_lengths [CharP K p] (hp : p.Prime) (l h s k : ℤ) :
    (∃ w : Word, image K p p w ≠ 0 ∧ Shape w l h s ∧ (w.length : ℤ) = k) ↔
    0 ≤ l ∧ 0 ≤ h ∧ -l ≤ s ∧ s ≤ h ∧ l+h < p ∧
      (l+h = 0 → k = 0) ∧ shortest l h s ≤ k ∧ 2 ∣ k-s := by
  simp only [←lengths hp,active_image K hp,active_iff hp]

def longWord (p : ℕ) := downs (p-1) ++ [U,D] ++ ups (p-1)
def shortWord (p : ℕ) := downs (p-1) ++ ups (p-1)

theorem act_up {R : Type} [Ring R] (u d : R) (n : ℕ) :
    act u d (ups n) = u^n := by
  induction n with
  | zero => simp [ups,act]
  | succ n ih => rw [show ups (n+1) = U :: ups n from List.replicate_succ ..,
      act,operator,ih,pow_succ]

theorem source_difference {R : Type} [Ring R] (u d : R) (h : d*u = u*d+1) (hp : 0 < p) :
    act u d (longWord p) = act u d (shortWord p) + u^p * d^p := by
  simp only [longWord,shortWord,act_append,act_up,act_down,act,operator,one_mul,h]
  rw [add_mul,one_mul,mul_add,←mul_assoc,←mul_assoc,←pow_succ, mul_assoc,
    ←pow_succ',Nat.sub_add_cancel hp,add_comm]

theorem source_separated (hp : 0 < p) :
    image K 0 0 (longWord p) ≠ image K 0 0 (shortWord p) := by
  intro h
  let u := raise K 0
  let d := lower K + 1
  have he : d*u = u*d+1 := by
    have ha : lower K * u = u * lower K + 1 := by
      ext f i
      rw [mul_apply_eq_comp,lower_apply,raise_apply,LinearMap.add_apply,Pi.add_apply,
        mul_apply_eq_comp,one_apply_eq_self,Nat.cast_add_one,add_mul,one_mul]
      simp only [zero_dvd_iff,Nat.succ_ne_zero,ite_false]
      congr 1
      cases i
      · simp [raise_zero,u]
      · simp [raise_apply,u,lower_apply]
    rw [show d = lower K + 1 from rfl,add_mul,mul_add,ha,one_mul,mul_one,add_assoc,add_comm 1,
      ← add_assoc]
  have hb := (presented K _ _ _ _).mp h _ u d he (fun hn => (hn rfl).elim)
    (fun hn => (hn rfl).elim)
  rw [source_difference _ _ he hp] at hb
  have hz : u^p*d^p = 0 := add_left_cancel (hb.trans (add_zero _).symm)
  have hd : d (basis K 0) = basis K 0 := by
    have hl : lower K (basis K 0) = 0 := by
      funext i
      simp [lower_apply,basis]
    rw [show d = lower K + 1 from rfl,LinearMap.add_apply,hl,zero_add,one_apply_eq_self]
  have hd' (n : ℕ) : (d^n) (basis K 0) = basis K 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,hd]
  have hu (n : ℕ) : (u^n) (basis K 0) n = 1 := by
    induction n with
    | zero => simp [basis]
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,raise_apply]
      simpa using ih
  have e := DFunLike.congr_fun hz (basis K 0)
  rw [mul_apply_eq_comp,hd'] at e
  have k := hu p
  rw [e] at k
  exact zero_ne_one k

/-- The motivating pair on pp. 62–63, including separation in the unquotiented algebra. -/
theorem motivating_pair (hp : p.Prime) :
    image K 0 0 (longWord p) ≠ image K 0 0 (shortWord p) ∧
    image K p 0 (longWord p) = image K p 0 (shortWord p) ∧
    image K 0 p (longWord p) = image K 0 p (shortWord p) ∧
    image K p p (longWord p) = image K p p (shortWord p) := by
  refine ⟨source_separated K hp.pos,?_,?_,?_⟩
  · unfold image
    rw [source_difference _ _ (rel_comm K p 0) hp.pos,rel_up K _ _ hp.ne_zero,zero_mul,add_zero]
  · unfold image
    rw [source_difference _ _ (rel_comm K 0 p) hp.pos,rel_down K _ _ hp.ne_zero,mul_zero,add_zero]
  · unfold image
    rw [source_difference _ _ (rel_comm K p p) hp.pos,rel_up K _ _ hp.ne_zero,zero_mul,add_zero]

end WeylWalk
