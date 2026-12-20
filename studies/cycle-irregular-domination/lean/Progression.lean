import Cycle

namespace Cycles

/-- The affine function q ↦ a*q + b over the nonnegative integers. -/
structure A where
  a : ℤ
  b : ℤ

namespace A

def val (x : A) (q : ℕ) := x.a*q + x.b
def add (x y : A) : A := ⟨x.a+y.a,x.b+y.b⟩
def sub (x y : A) : A := ⟨x.a-y.a,x.b-y.b⟩
def less (x y : A) := decide (x.a ≤ y.a) && decide (x.b < y.b)

theorem add_val (x y : A) (q : ℕ) : (x.add y).val q = x.val q + y.val q := by
  simp only [val,add]; ring

theorem sub_val (x y : A) (q : ℕ) : (x.sub y).val q = x.val q - y.val q := by
  simp only [val,sub]; ring

theorem lt {x y : A} (h : x.less y) (q : ℕ) : x.val q < y.val q := by
  simp only [less,Bool.and_eq_true,decide_eq_true_eq] at h
  have e := mul_le_mul_of_nonneg_right h.1 (show 0 ≤ (q : ℤ) by omega)
  unfold val
  omega

end A

/-- first, increment, number of terms. -/
structure AP where
  f : A
  d : ℤ
  n : A

namespace AP

def term (x : AP) (q i : ℕ) : ℤ := x.f.val q + x.d*i
def values (x : AP) (q : ℕ) := (List.range (x.n.val q).toNat).map (x.term q)
def stop (x : AP) : A := ⟨x.f.a + x.d*x.n.a, x.f.b + x.d*(x.n.b-1)⟩
def low (x : AP) := if x.d < 0 then x.stop else x.f
def high (x : AP) := if x.d < 0 then x.f else x.stop

def safe (N : A) (x : AP) :=
  A.less ⟨0,0⟩ x.n && (decide (x.d ≠ 0) || (decide (x.n.a = 0) && decide (x.n.b = 1))) &&
    A.less ⟨0,-1⟩ x.low && x.high.less N

def residue (x y : AP) (k : ℤ) :=
  decide (x.d % k = 0) && decide (y.d % k = 0) &&
  decide (x.f.a % k = y.f.a % k) && decide (x.f.b % k ≠ y.f.b % k)

def apart (x y : AP) :=
  x.high.less y.low || y.high.less x.low || x.residue y 2 || x.residue y 3

theorem interval {x : AP} {q i : ℕ} (hi : i < (x.n.val q).toNat) :
    x.low.val q ≤ x.term q i ∧ x.term q i ≤ x.high.val q := by
  have e : x.stop.val q = x.f.val q + x.d*(x.n.val q - 1) := by
    simp only [stop,A.val]; ring
  have hi' : (i : ℤ) ≤ x.n.val q - 1 := by omega
  unfold low high term
  split
  · next h =>
    exact ⟨by rw [e]; exact add_le_add_right (mul_le_mul_of_nonpos_left hi' h.le) _,
      by have := Int.mul_nonpos_of_nonpos_of_nonneg h.le (show 0 ≤ (i : ℤ) by omega); omega⟩
  · next h =>
    have hd : 0 ≤ x.d := by omega
    exact ⟨by have := Int.mul_nonneg hd (show 0 ≤ (i : ℤ) by omega); omega,
      by rw [e]; exact add_le_add_right (mul_le_mul_of_nonneg_left hi' hd) _⟩

theorem within {x : AP} {N : A} {q : ℕ} {u : ℤ} (h : safe N x)
    (hu : u ∈ x.values q) : Vertex (N.val q) u := by
  simp only [safe,Bool.and_eq_true] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  have b := interval (x := x) (q := q) (List.mem_range.mp hi)
  have m := A.lt h.1.2 q
  have p := A.lt h.2 q
  simp only [A.val,zero_mul,zero_add] at m
  unfold Vertex A.val at *
  omega

theorem unique {x : AP} {N : A} (h : safe N x) (q : ℕ) : (x.values q).Nodup := by
  simp only [safe,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  refine List.nodup_range.map_on ?_
  intro i hi j hj e
  rcases h.1.1.2 with hd|⟨a,b⟩
  · unfold term at e
    have he := mul_left_cancel₀ hd (add_left_cancel e)
    omega
  · simp only [List.mem_range,A.val,a,b,zero_mul,zero_add] at hi hj
    omega

theorem different {x y : AP} {k : ℤ} (h : x.residue y k) (q i j : ℕ) :
    x.term q i ≠ y.term q j := by
  simp only [residue,Bool.and_eq_true,decide_eq_true_eq] at h
  intro eq
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := h
  have h1 : (x.f.a*q) % k = (y.f.a*q) % k := by
    rw [Int.mul_emod,Int.mul_emod y.f.a,c]
  have h2 : x.d*i % k = 0 := by rw [Int.mul_emod,a]; simp
  have h3 : y.d*j % k = 0 := by rw [Int.mul_emod,b]; simp
  apply e
  have eq' : x.f.b = y.f.b + (y.f.a*q - x.f.a*q) + (y.d*j - x.d*i) := by
    unfold term A.val at eq
    omega
  have cancel (a b : ℤ) (ha : a % k = b % k) : (a-b) % k = 0 := by
    rw [Int.sub_emod,ha,sub_self,Int.zero_emod]
  rw [eq', Int.add_emod, cancel _ _ (h3.trans h2.symm),add_zero, Int.emod_emod,
    Int.add_emod,cancel _ _ h1.symm,add_zero,Int.emod_emod]

theorem ne {x y : AP} {q : ℕ} (h : x.apart y) {u v : ℤ}
    (hu : u ∈ x.values q) (hv : v ∈ y.values q) : u ≠ v := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
  have a := interval (x := x) (q := q) (List.mem_range.mp hi)
  have b := interval (x := y) (q := q) (List.mem_range.mp hj)
  simp only [apart,Bool.or_eq_true] at h
  rcases h with ((h|h)|h)|h
  · have := A.lt h q; omega
  · have := A.lt h q; omega
  · exact different h q i j
  · exact different h q i j

end AP
end Cycles
