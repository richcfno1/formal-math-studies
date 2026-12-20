import Intermediate.TernaryLocal

/-! Alignment inside a long match. The first boundary strictly to the
right of the start is recognized by its preceding suffix or its following
prefix. Consequently the two aligned boundary indices differ by d. -/
namespace Ternary
variable {m z : Nat} {w : Word} {i p t x k d : Nat}

theorem before (s : Size m z) (w : Word) {i x k : Nat}
    (hk : 0 < k) (hk' : k ≤ width (flag m z x)) (he : edge m z (x+1) = i+k) :
    image s w i = glyph (flag m z x) (w x) (width (flag m z x) - k) := by
  rw [step s] at he
  rw [show i = edge m z x + (width (flag m z x) - k) by omega,read _ _ _ _ (by omega)]

theorem boundary (s : Size m z) (hw : Good m w)
    (hm : Matches (image s w) i p t) (ht : 23 ≤ t)
    (hk : 0 < k) (hk' : k ≤ width (flag m z x)) (he : edge m z (x+1) = i+k) :
    ∃ y, edge m z y = i+p+k := by
  have hi := widths (flag m z x)
  by_cases large : 7 ≤ k
  · obtain ⟨y,r,hr,hy⟩ := locate s (i+p+k-7)
    have hy' := widths (flag m z y)
    have h : r+7 = width (flag m z y) := by
      apply suffix_test (flag m z y) (flag m z (y+1)) (flag m z x)
        _ _ (w x) (adjacent s hw y) ⟨r,by omega⟩ hr
      intro j
      change two _ _ _ _ (r+j.val) = _
      rw [← read_two s w y _ (by omega),
        show edge m z y+(r+j.val) = i+p+(k-7+j.val) by omega,
        ← hm _ (by omega)]
      have hstep := step s x
      rw [show i+(k-7+j.val) = edge m z x+(width (flag m z x)-7+j.val) by omega,
          read _ _ _ _ (by omega)]
    exact ⟨y+1,by rw [step s];omega⟩
  · obtain ⟨y,r,hr,hy⟩ := locate s (i+p+k)
    have hy' := widths (flag m z y)
    have h : r = 0 := by
      apply prefix_test (flag m z y) (flag m z (y+1)) (flag m z (x+1))
        _ _ (w (x+1)) (adjacent s hw y) ⟨r,by omega⟩ hr
      intro j
      change two _ _ _ _ (r+j.val) = _
      rw [← read_two s w y _ (by omega),
        show edge m z y+(r+j.val) = i+p+(k+j.val) by omega,
        ← hm _ (by omega),←Nat.add_assoc,← he,
        read _ _ _ _ (by have := widths (flag m z (x+1));omega)]
    exact ⟨y,by omega⟩

/-- If the two aligned intervals both start at a long block, the arc
between them is made up exclusively of long blocks. Otherwise no common
block is longer than 19 except when the distance is exactly 23d. -/
def scale (p d : Nat) := if p = 23*d then 23 else 19

theorem width_le (s : Size m z) (half : 2*p ≤ total m z)
    (eq : edge m z (x+d) = edge m z x+p) (same : flag m z x = flag m z (x+d)) :
    width (flag m z x) ≤ scale p d := by
  cases h : flag m z x with
  | false => unfold scale; change 19 ≤ _; split <;> omega
  | true =>
    have e := long_run s half eq h (same.symm.trans h)
    simp [width,scale,e]

/-- The first (possibly partial) block is compared from the right. -/
theorem first (s : Size m z) (half : 2*p ≤ total m z)
    (hm : Matches (image s w) i p t) (ht : 23 ≤ t)
    (hk : 0 < k) (hk' : k ≤ width (flag m z x)) (he : edge m z (x+1) = i+k)
    (eq : edge m z (x+1+d) = edge m z (x+1)+p) :
    w x = w (x+d) ∧ k ≤ scale p d := by
  have hi := widths (flag m z x)
  have hj := widths (flag m z (x+d))
  rw [show x+1+d = x+d+1 by omega] at eq
  have chars := hm (k-1) (by omega)
  rw [before s w (x:=x) (k:=1) (by decide) (by omega) (by omega),
      before s w (x:=x+d) (k:=1) (by decide) (by omega) (by omega),
      tail,tail] at chars
  refine ⟨chars,?_⟩
  by_cases small : k ≤ 19
  · unfold scale; split <;> omega
  have types := hm (k-14) (by omega)
  rw [before s w (x:=x) (k:=14) (by decide) (by omega) (by omega),
      before s w (x:=x+d) (k:=14) (by decide) (by omega) (by omega),
      ← chars] at types
  have same := at_right _ _ _ types
  rw [step s,step s,← same] at eq
  exact Nat.le_trans hk' (width_le s half (by omega) same)

end Ternary
