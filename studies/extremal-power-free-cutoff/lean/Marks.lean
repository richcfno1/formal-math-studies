import Threshold
namespace Powers

def Delta (d : Bool) := if d then 3 else 1

/-- One odd residue for each orientation. -/
def Mark (d : Bool) (b x : ℕ) :=
  ∃ k t : ℕ, b=2^k ∧ x=(4*t+Delta d)*b

theorem scale {p : ℕ} (pos : 0<p) : ∃ k : ℕ, 2^k≤p ∧ p<2*2^k := by
  refine ⟨p.log2,Nat.log2_self_le (by omega),?_⟩
  rw [Nat.mul_comm,←Nat.pow_succ]
  exact Nat.lt_log2_self

theorem odd_scale {k j a c : ℕ} (h : a%2=1) (g : c%2=1)
    (e : a*2^k=c*2^j) : k=j ∧ a=c := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp_all
    | succ j =>
      rw [Nat.pow_succ,←Nat.mul_assoc,Nat.pow_zero,Nat.mul_one] at e
      omega
  | succ k ih =>
    cases j with
    | zero =>
      rw [Nat.pow_succ,←Nat.mul_assoc,Nat.pow_zero,Nat.mul_one] at e
      omega
    | succ j =>
      rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc] at e
      have t := ih (j:=j) (by omega)
      omega

theorem Mark.unique {b c x : ℕ} {d f : Bool} (u : Mark d b x) (v : Mark f c x) :
    d=f ∧ b=c := by
  obtain ⟨k,t,rfl,e⟩ := u
  obtain ⟨j,r,rfl,h⟩ := v
  obtain ⟨rfl,g⟩ := odd_scale (by cases d <;> simp [Delta] <;> omega)
    (by cases f <;> simp [Delta] <;> omega) (e.symm.trans h)
  refine ⟨?_,rfl⟩
  cases d <;> cases f <;> simp [Delta] at * <;> omega

theorem mark_exists {k b l r : ℕ} (d : Bool) (e : b=2^k) (gap : l+4*b≤r+1) :
    ∃ x, Mark d b x ∧ 0<x ∧ l≤x ∧ x≤r := by
  have bp : 0<b := e ▸ Nat.two_pow_pos k
  let t := l/(4*b)
  have u := Nat.div_add_mod l (4*b)
  have v := Nat.mod_lt l (show 0<4*b by omega)
  rw [Nat.mul_right_comm] at u
  have low : 4*t*b≤l := by unfold t;omega
  have up : l<4*t*b+4*b := by unfold t;omega
  have bounds : b≤Delta d*b ∧ Delta d*b≤3*b := by
    cases d <;> simp [Delta] <;> omega
  by_cases ok : l≤(4*t+Delta d)*b
  · refine ⟨_,⟨k,t,e,rfl⟩,?_,ok,?_⟩ <;> rw [Nat.add_mul] <;> omega
  · refine ⟨_,⟨k,t+1,e,rfl⟩,?_,?_,?_⟩ <;>
      rw [Nat.add_mul] at ok <;> rw [Nat.add_mul,Nat.mul_succ,Nat.add_mul] <;> omega
theorem opposite {b x : ℕ} (h : Mark false b x) : Mark true b (x+2*b) := by
  obtain ⟨k,t,g,rfl⟩ := h
  exact ⟨k,t,g,by rw [←Nat.add_mul];rfl⟩
end Powers
