import Monotone

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

theorem avg_inv (f : Word n → ℝ) {r : Word n → Word n} (h : Function.Involutive r) :
    avg (fun w => f (r w)) = avg f := by
  unfold avg
  rw [Fintype.sum_equiv (h.toPerm r) (fun w => f (r w)) f (fun _ => rfl)]

def flip (j : Fin n) (w : Word n) : Word n :=
  fun i => if i = j then !(w i) else w i

theorem flip_inv (j : Fin n) : Function.Involutive (flip j) := by
  intro w
  ext i
  by_cases e : i=j <;> simp [flip,e]

theorem bit_half (j : Fin n) : prob (fun w : Word n => w j = true) = 1/2 := by
  have e := avg_inv (fun w => flag (w j = true)) (flip_inv j)
  have s : avg (fun w => flag (flip j w j = true) + flag (w j = true)) = 1 := by
    refine Eq.trans ?_ (avg_const (n := n) 1)
    apply avg_eq
    intro w
    cases h : w j <;> simp [flip,h,flag]
  rw [avg_add,e] at s
  unfold prob
  linarith

def exchange (s k : ℕ) (h : s+k+k ≤ n) (i : Fin n) : Fin n :=
  if _ : s ≤ i.val ∧ i.val < s+k then ⟨n-k+(i.val-s),by omega⟩
  else if _ : n-k ≤ i.val then ⟨s+(i.val-(n-k)),by omega⟩ else i

theorem exchange_inv {s k : ℕ} (h : s+k+k ≤ n) : Function.Involutive (exchange s k h) := by
  intro i
  apply Fin.ext
  unfold exchange
  split
  · rename_i h1
    rw [dite_eq_right (by dsimp; omega),dite_eq_left (by dsimp; omega)]
    dsimp
    omega
  split
  · rw [dite_eq_left (by dsimp; omega)]
    dsimp
    omega
  rfl

theorem exchange_words {s k : ℕ} (h : s+k+k ≤ n) :
    Function.Involutive (fun w : Word n => w ∘ exchange s k h) := by
  intro w
  ext i
  simp [exchange_inv h i]

theorem exchange_ones {s k : ℕ} (h : s+k+k ≤ n) (w : Word n) :
    ones (w ∘ exchange s k h) s k = ones w (n-k) k := by
  refine sum_bij (fun i _ => exchange s k h i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_seg] at hi ⊢
    rw [exchange,dite_eq_left hi]
    dsimp
    omega
  · exact fun _ _ _ _ e => (exchange_inv h).injective e
  · intro i hi
    refine ⟨exchange s k h i,?_,exchange_inv h i⟩
    rw [mem_seg] at hi ⊢
    unfold exchange
    split_ifs <;> (try dsimp only at *) <;> omega

theorem exchange_prob {s k : ℕ} (h : s+k+k ≤ n) (t : ℕ) :
    prob (n := n) (High s k t) = prob (n := n) (High (n-k) k t) := by
  unfold prob High
  rw [← avg_inv (fun w => flag (t ≤ ones w s k)) (exchange_words h)]
  simp only [exchange_ones]

end
end PN
