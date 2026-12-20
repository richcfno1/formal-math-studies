import Five.Statement

namespace Five
open LimitWords

/-- A variable length image of a six-letter word. -/
structure Image (c : Code) where
  input : Stream 6
  safe : Safe input
  checked : Checked c

namespace Image
variable {c : Code} (v : Image c)

def tile (n : Nat) := c.block (v.input n)
def window (n : Nat) := join (v.tile n) (v.tile (n+1))

def start : Nat → Nat
  | 0 => 0
  | n+1 => start n + (v.tile n).len

theorem size (n : Nat) : 12*c.H ≤ (v.tile n).len ∧ (v.tile n).len ≤ 13*c.H :=
  v.checked.size _

theorem adj (n : Nat) : v.input n ≠ v.input (n+1) := by
  intro e
  have h := within (by decide) v.safe n (n+1) (by omega) e
  omega

theorem tests (n : Nat) :
    (v.window n).valid = true ∧ tableTest (v.tile n) (v.tile (n+1)) c.table 4 = true ∧
    tableTest (v.tile n) (v.tile (n+1)) c.table 40 = true := by
  have h := v.checked.pair _ _ (v.adj n)
  simp only [Code.validPair, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem distance (n d : Nat) :
    v.start n + 12*(d*c.H) ≤ v.start (n+d) ∧ v.start (n+d) ≤ v.start n + 13*(d*c.H) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, start, Nat.succ_mul d c.H]
    have := v.size (n+d)
    omega

theorem mono {n m : Nat} (h : n ≤ m) : v.start n ≤ v.start m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have := v.distance n d
  omega

theorem position (i : Nat) : ∃ n, v.start n ≤ i ∧ i < v.start (n+1) := by
  have hc := v.checked.high
  induction i with
  | zero =>
    have := v.size 0
    refine ⟨0, by simp [start], ?_⟩
    rw [start, start]; omega
  | succ i ih =>
    obtain ⟨n,lo,hi⟩ := ih
    by_cases e : i+1 < v.start (n+1)
    · exact ⟨n, by omega, e⟩
    have := v.size (n+1)
    refine ⟨n+1, by omega, ?_⟩
    rw [start]; omega

theorem inside (i : Nat) : ∃ n t, t < (v.tile n).len ∧ i = v.start n + t := by
  obtain ⟨n,lo,hi⟩ := v.position i
  rw [start] at hi
  exact ⟨n,i-v.start n, by omega, by omega⟩

noncomputable def output : Stream 5 := fun i =>
  let n := Classical.choose (v.position i)
  (v.tile n).read (i-v.start n)

theorem read (n t : Nat) (ht : t < (v.tile n).len) :
    v.output (v.start n+t) = (v.tile n).read t := by
  let j := v.start n+t
  let m := Classical.choose (v.position j)
  have hp : v.start m ≤ j ∧ j < v.start (m+1) := Classical.choose_spec (v.position j)
  have hn : j < v.start (n+1) := by rw [start]; unfold j; omega
  have eq : m = n := by
    by_cases h : n < m
    · have := v.mono (show n+1 ≤ m by omega)
      omega
    by_cases g : m < n
    · have := v.mono (show m+1 ≤ n by omega)
      unfold j at hp
      omega
    omega
  change (v.tile m).read (j-v.start m) = _
  rw [eq, show j-v.start n = t by unfold j; omega]

theorem readWindow (n t : Nat) (ht : t < (v.window n).len) :
    v.output (v.start n+t) = (v.window n).read t := by
  change t < (v.tile n).len+(v.tile (n+1)).len at ht
  unfold window
  by_cases e : t < (v.tile n).len
  · rw [left _ _ _ e, v.read n t e]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [right, ← Nat.add_assoc, ← start, v.read (n+1) k (by omega)]

theorem fits (n i : Nat) (hi : i < (v.tile n).len) :
    i + 12*c.H < (v.window n).len := by
  change _ < (v.tile n).len+(v.tile (n+1)).len
  have := v.size (n+1)
  omega

/-- A repeated complete grid marker identifies both the input letter
and the exact displacement of the two tile boundaries. -/
theorem align (n j p : Nat) (hj : j < 13)
    (rep : ∀ d, d < c.H →
      v.output (v.start n + markAt (v.tile n) c.H j + d) =
      v.output (v.start n + markAt (v.tile n) c.H j + p + d)) :
    ∃ m, v.input n = v.input m ∧ v.start n + p = v.start m := by
  let k := markAt (v.tile n) c.H j
  obtain ⟨m,i,hi,eq⟩ := v.inside (v.start n+k+p)
  have f := v.fits m i hi
  have mat : ∀ d, d < c.H → (v.tile n).read (k+d) = (v.window m).read (i+d) := by
    intro d hd
    have sz := v.size n
    have le : k ≤ (v.tile n).len-c.H := Nat.min_le_right _ _
    rw [← v.read n _ (by omega), ← v.readWindow m _ (by omega),
      ← Nat.add_assoc, ← Nat.add_assoc (v.start m), ← eq]
    exact rep d hd
  have sync := locate (v.tests m).1 v.checked.small
    (v.checked.mark _ _ (v.adj m) (v.input n)) hj hi
    (show i+c.H ≤ (v.window m).len by omega) mat
  have e : i = k := sync.2
  exact ⟨m, beq_iff_eq.mp sync.1, by omega⟩

theorem nearby (i : Nat) :
    ∃ n j, j < 13 ∧ i ≤ v.start n + markAt (v.tile n) c.H j ∧
        v.start n + markAt (v.tile n) c.H j ≤ i+c.H := by
  obtain ⟨n,t,ht,rfl⟩ := v.inside i
  have pos := v.checked.high
  have sz := v.size n
  by_cases bound : (v.tile n).len-c.H ≤ t
  · refine ⟨n+1,0,by decide,?_⟩
    simp only [markAt, Nat.zero_mul, Nat.zero_min, Nat.add_zero, start]
    omega
  let j := t/c.H+1
  have hj : t/c.H < 12 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have ht' : t < j*c.H := (Nat.div_lt_iff_lt_mul (by omega)).mp (by unfold j; omega)
  have small : j*c.H ≤ t+c.H := by
    rw [show j = t/c.H+1 from rfl, Nat.succ_mul]
    have := Nat.div_mul_le_self t c.H
    omega
  refine ⟨n,j,by unfold j; omega,?_⟩
  unfold markAt
  omega

end Image
end Five
