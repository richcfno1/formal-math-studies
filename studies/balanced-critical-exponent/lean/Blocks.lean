import Holes

namespace Balance

open Finset
open scoped Classical
noncomputable section

variable {d : ℕ} {w : Word d}

theorem aligned_all (bal : Balanced w) {m i p : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (full : ∀ x j, 0 < num w x j m) (diff : ∀ j, w (j+1) ≠ w j)
    (const : ∀ j, w (i+j*p) = w i) :
    ∀ x, FixedCounts w x i (m*p+1).factorial := by
  intro x
  by_cases e : w i = x
  · have away (j : ℕ) : w (i+1+j*p) ≠ x := by
      rw [Nat.add_right_comm i,← e,← const j]
      exact diff _
    have f := factorial_period bal x hp hm (full x) away
    let L := (m*p+1).factorial
    obtain ⟨t,ht⟩ : p ∣ L := Nat.dvd_factorial (by omega)
      (Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ hm))
    have row (j : ℕ) : w (i+j*L) = x := by
      rw [ht,Nat.mul_comm p t,← Nat.mul_assoc,const,e]
    have shift (j : ℕ) : num w x (i+j*L) L = num w x (i+1+j*L) L := by
      have z := num_head w x (i+j*L) L
      rw [num,Nat.add_assoc i,← Nat.succ_mul,row,row,Nat.add_right_comm i] at z
      omega
    intro j
    change num w x (i+j*L) L = num w x i L
    rw [shift,show num w x (i+1+j*L) L = num w x (i+1) L from f j]
    simpa using (shift 0).symm
  · exact factorial_period bal x hp hm (full x) (fun j => by rw [const]; exact e)

theorem middle {f : ℕ → ℕ} {a b : ℕ} (ab : a < b) (eq : f a = f b)
    (same : ∀ i j, f (i+1) + f j ≤ f (j+1) + f i + 1) :
    f a = f (a+1) := by
  rcases le_total (f a) (f (a+1)) with w|w
  · by_contra! bad
    have mon : Monotone f := monotone_nat_of_le_succ (fun j => by have := same a j; omega)
    have := mon (show a+1 ≤ b by omega)
    omega
  · by_contra! bad
    have mon : Antitone f := antitone_nat_of_succ_le (fun j => by have := same j a; omega)
    have := mon (show a+1 ≤ b by omega)
    omega

theorem square (bal : Balanced w) {i p : ℕ} (all : ∀ x, FixedCounts w x i p) :
    ∃ a, Match w a p p := by
  let atRow (j : ℕ) := i+j*p
  let block (j : ℕ) (k : Fin p) := w (atRow j + k.val)
  obtain ⟨a,b,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite block
  obtain ⟨a,b,ab,eq⟩ : ∃ a b, a < b ∧ block a = block b := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨a,b,h,eq⟩
    · exact ⟨b,a,h,eq.symm⟩
  have succ (j : ℕ) : atRow (j+1) = atRow j + p := by
    unfold atRow
    rw [Nat.succ_mul,Nat.add_assoc]
  have pre (x : Fin d) (r : ℕ) (hr : r ≤ p) :
      num w x (atRow a) r = num w x (atRow b) r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have z : w (atRow a + r) = w (atRow b + r) := congrFun eq ⟨r,hr⟩
      simp only [num,ih (by omega),z]
  have adj (x : Fin d) (r : ℕ) (hr : r ≤ p) :
      num w x (atRow a) r = num w x (atRow a+p) r := by
    rw [← succ]
    apply middle (f:=fun j => num w x (atRow j) r) ab (pre x r hr)
    intro j k
    have z (t : ℕ) :
        num w x i p + num w x (atRow (t+1)) r =
          num w x (atRow t) r + num w x (atRow t+r) p := by
      rw [succ,← show num w x (atRow t) p = num w x i p from all x t,
        ← num_cat, Nat.add_comm p r,num_cat]
    have := z j
    have := z k
    have := bal x (atRow j+r) (atRow k+r) p
    omega
  refine ⟨atRow a,?_⟩
  intro j hj
  let x := w (atRow a+j)
  have e := adj x (j+1) hj
  rw [num,num,adj x j hj.le] at e
  by_contra! bad
  have z : w (atRow a+j) = x := rfl
  rw [ite_eq_left z,ite_eq_right (show w (atRow a+p+j) ≠ x from Ne.symm bad)] at e
  omega

end
end Balance
