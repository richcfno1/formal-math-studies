import Intermediate.TernaryAlign

namespace Ternary
variable {m z : Nat} {w : Word} {i p t x d : Nat}

/-- Compare successive aligned blocks from the left. A match long enough
to include a further block determines the type of the current block. -/
theorem aligned (s : Size m z) (half : 2*p ≤ total m z)
    (eq : edge m z (x+d) = edge m z x+p)
    (hm : Matches (image s w) (edge m z x) p t)
    (j : Nat) (hj : scale p d * j < t) : w (x+j) = w (x+d+j) := by
  induction j generalizing x t with
  | zero =>
    have hit := hm 0 (by omega)
    rw [← eq, read _ _ _ _ (by have := widths (flag m z x); omega),
      read _ _ _ _ (by have := widths (flag m z (x+d)); omega), head, head] at hit
    exact hit
  | succ j ih =>
    rw [Nat.mul_succ] at hj
    have lo : 19 ≤ scale p d := by unfold scale; split <;> omega
    have hi := widths (flag m z x)
    have hi' := widths (flag m z (x+d))
    have match0 := hm 0 (by omega)
    rw [← eq,read _ _ _ _ (by omega),read _ _ _ _ (by omega),head,head] at match0
    have match9 := hm 9 (by omega)
    rw [← eq,read _ _ _ _ (by omega),read _ _ _ _ (by omega),← match0] at match9
    have same := at_left _ _ _ match9
    have le := width_le s half eq same
    rw [show x+(j+1) = x+1+j by omega,show x+d+(j+1) = x+1+d+j by omega]
    apply ih (t:=t-width (flag m z x)) _ _ (by omega)
    · rw [show x+1+d = x+d+1 by omega,step s,step s,eq,same]
      omega
    · intro r hr
      rw [step s, Nat.add_assoc,show edge m z x+width (flag m z x)+p+r =
         edge m z x+p+(width (flag m z x)+r) by omega]
      exact hm _ (by omega)

/-- Compress a comparison at distance p to one at parent distance d. -/
theorem long (s : Size m z) (hw : Good m w)
    (half : 2*p ≤ total m z) (large : 30 ≤ p) :
    ¬ Matches (image s w) i p (3*p/4+1) := by
  intro hm
  obtain ⟨x,r,hr,hi⟩ := locate s i
  let k := width (flag m z x) - r
  have hk : 0 < k := by omega
  have hk' : k ≤ width (flag m z x) := by omega
  have he : edge m z (x+1) = i+k := by rw [step s]; omega
  obtain ⟨y,hy⟩ := boundary s hw hm (by omega) hk hk' he
  have lt : x+1 < y := (edge_lt s).mp (by omega)
  let d := y-(x+1)
  have pos : 0 < d := by omega
  have eq : edge m z (x+1+d) = edge m z (x+1)+p := by
    rw [show x+1+d=y by omega]; omega
  have hd := growth s (x+1) d
  have hm' : d < m := by
    have := s.big
    have := s.few
    unfold total at half
    omega
  obtain ⟨same,bound⟩ := first s half hm (by omega) hk hk' he eq
  apply hw.safe x d pos hm'
  intro j hj
  cases j with
  | zero => exact same
  | succ j =>
    have room : scale p d * j < 3*p/4+1-k := by
      unfold scale at bound ⊢
      split <;> split at bound <;> omega
    rw [show x+(j+1) = x+1+j by omega,show x+d+(j+1) = x+1+d+j by omega]
    apply aligned s half eq _ j room
    intro a ha
    rw [he, Nat.add_assoc, show i+k+p+a = i+p+(k+a) by omega]
    exact hm _ (by omega)

theorem preserve (s : Size m z) (hw : Good m w) : Good (total m z) (image s w) := by
  apply good_of_half (image_per s hw)
  intro i p hp half
  by_cases sm : p < 30
  · exact short s hw i p hp sm
  · exact long s hw half (by omega)

end Ternary
