import Intermediate.IGridClosurePerm

/-!
# Attainable lengths

One ordinary tile contributes P positions. A closed run of either
special kind contributes c or c−1 copies of P+1. Choose the number
of special tiles in the desired residue class modulo P, just above
the point at which all combinations of c and c−1 are possible.
-/
namespace IGrid

theorem split_count {c f : Nat} (hc : 2 ≤ c) (hf : c*(c-1) ≤ f) :
    ∃ i j, f=i*c+j*(c-1) := by
  let q := f/(c-1)
  let r := f%(c-1)
  have pos : 0<c-1 := by omega
  have high : c ≤ q := (Nat.le_div_iff_mul_le pos).mpr hf
  have low : r<c-1 := Nat.mod_lt f pos
  have decomp : (c-1)*q + r = f := Nat.div_add_mod _ _
  refine ⟨r,q-r,?_⟩
  calc
    f = (r+(q-r))*(c-1)+r := by
      rw [Nat.add_sub_of_le (by omega : r ≤ q),Nat.mul_comm q]
      exact decomp.symm
    _ = r*((c-1)+1)+(q-r)*(c-1) := by
      rw [Nat.add_mul, Nat.mul_succ]
      omega
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ c)]

theorem lengths_at (P c L : Nat) (hp : 0<P) (hc : 2≤c)
    (hl : (c*(c-1)+P)*(P+1) ≤ L) :
    ∃ i j k : Nat, 0 < i*c+j*(c-1)+k ∧ L=(i*c+j*(c-1))*(P+1)+k*P := by
  let a := c*(c-1)
  let f := a+(L-a)%P
  let q := (L-a)/P
  have hc' : 0 < a := Nat.mul_pos (by omega) (by omega)
  have he : a+P ≤ L := Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0<P+1)) hl
  have rem := Nat.mod_lt (L-a) hp
  have h1 : a ≤ f := by omega
  have h2 : f ≤ a+P := by omega
  have fit := Nat.le_trans (Nat.mul_le_mul_right (P+1) h2) hl
  have decomp : q*P+f = L := by
    have e : P*q+(L-a)%P = L-a := Nat.div_add_mod (L-a) P
    rw [Nat.mul_comm q]
    omega
  have high : f ≤ q := by
    rw [Nat.mul_succ] at fit
    exact (Nat.mul_le_mul_right_iff hp).mp (by omega)
  obtain ⟨i,j,hij⟩ := split_count hc h1
  refine ⟨i,j,q-f,by omega,?_⟩
  rw [← hij,Nat.mul_succ,show f*P+f+(q-f)*P = (f+(q-f))*P+f by
      rw [Nat.add_mul f (q-f)];omega,
    Nat.add_sub_of_le high]
  exact decomp.symm

theorem lengths (P c : Nat) (hp : 0<P) (hc : 2≤c) :
    ∃ N : Nat, ∀ L : Nat, N ≤ L → ∃ i j k : Nat,
      0 < i*c+j*(c-1)+k ∧ L=(i*c+j*(c-1))*(P+1)+k*P :=
  ⟨(c*(c-1)+P)*(P+1),fun L => lengths_at P c L hp hc⟩

end IGrid
