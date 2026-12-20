import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Campbell
open scoped Classical


/-- Campbell's alphabet consists of *all* positive integers up to b. -/
inductive Form (b : ℕ) : ℕ → ℕ → Prop
  | leaf {x} : 1 ≤ x → x ≤ b → Form b x 1
  | add {x y i j} : Form b x i → Form b y j → Form b (x+y) (i+j)
  | mul {x y i j} : Form b x i → Form b y j → Form b (x*y) (i+j)

def cost (b n : ℕ) : ℕ :=
  if h : ∃ c, Form b n c then Nat.find h else 0

variable {b n c : ℕ}

theorem Form.pos (h : Form b n c) : 0<n ∧ 0<c := by
  induction h with
  | leaf hx _ => omega
  | add _ _ ha hb => omega
  | mul _ _ ha hb => exact ⟨Nat.mul_pos ha.1 hb.1,by omega⟩

theorem all_ones (hb : 1 ≤ b) (hn : 0 < n) : Form b n n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact .leaf le_rfl hb
    | succ n => exact (ih (by omega)).add (.leaf le_rfl hb)

theorem optimal (hb : 1 ≤ b) (hn : 0 < n) : Form b n (cost b n) := by
  have h : ∃ c, Form b n c := ⟨_,all_ones hb hn⟩
  rw [cost,dite_eq_left h]
  exact Nat.find_spec h

theorem Form.cost_le (e : Form b n c) : cost b n ≤ c := by
  have h : ∃ c, Form b n c := ⟨_,e⟩
  rw [cost,dite_eq_left h]
  exact Nat.find_min' h e

theorem Form.upper (e : Form b n c) (hb : 2 ≤ b) : n ≤ b^c := by
  induction e with
  | leaf _ h => rwa [pow_one]
  | @add x y i j a d ha hd =>
    have hi : 2 ≤ b^i := hb.trans (by
      simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1 ≤ i from a.pos.2))
    have hj : 2 ≤ b^j := hb.trans (by
      simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1 ≤ j from d.pos.2))
    rw [pow_add]
    nlinarith
  | mul _ _ ha hd => rw [pow_add];exact Nat.mul_le_mul ha hd

theorem powers (hb : 1 ≤ b) (hn : 0 < n) : Form b (b^n) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rw [pow_one];exact .leaf hb le_rfl
    | succ n => rw [pow_succ];exact (ih (by omega)).mul (.leaf hb le_rfl)

theorem cost_pow (hb : 2 ≤ b) (hn : 0 < n) : cost b (b^n) = n := by
  exact le_antisymm (powers (by omega) hn).cost_le
    ((Nat.pow_le_pow_iff_right hb).mp ((optimal (b:=b) (by omega) (by positivity)).upper hb))

end Campbell
