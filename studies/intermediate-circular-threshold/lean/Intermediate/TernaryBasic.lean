import Std

/-!
The two substitutions are those of Currie, Mol and Rampersad,
arXiv:1803.08145, Section 3. A period of the parent contains z blocks
of length 23 in a single run. All its other blocks have length 19.
-/
namespace Ternary
abbrev L := Fin 3
abbrev Word := Nat → L

def Matches (w : Word) (i p t : Nat) : Prop :=
  ∀ j, j < t → w (i+j) = w (i+p+j)

structure Good (m : Nat) (w : Word) : Prop where
  per : ∀ i, w (i+m) = w i
  safe : ∀ i p, 0 < p → p < m → ¬ Matches w i p (3*p/4+1)

/-- A match at a larger distance also gives one across the other arc. -/
theorem good_of_half {m : Nat} {w : Word} (per : ∀ i, w (i+m) = w i)
    (safe : ∀ i p, 0 < p → 2*p ≤ m → ¬ Matches w i p (3*p/4+1)) : Good m w := by
  refine ⟨per,?_⟩
  intro i p hp pm h
  by_cases half : 2*p ≤ m
  · exact safe i p hp half h
  apply safe (i+p) (m-p) (by omega) (by omega)
  intro j hj
  rw [show i+p+(m-p)+j = i+j+m by omega,per]
  exact (h j (by omega)).symm

structure Size (m z : Nat) : Prop where
  big : 40 ≤ m
  few : z ≤ 18

variable {m z : Nat}

theorem Size.pos (s : Size m z) : 0 < m := by have := s.big; omega

def width (b : Bool) : Nat := if b then 23 else 19

theorem widths (b : Bool) : 19 ≤ width b ∧ width b ≤ 23 := by cases b <;> decide

def glyph (b : Bool) (x : L) (j : Nat) : L :=
  let a := if b then [0,1,2,0,2,1,2,0,1,0,2,0,1,2,1,0,2,1,2,0,2,1,0]
                else [0,1,2,0,2,1,2,0,1,2,1,0,2,1,2,0,2,1,0]
  ⟨(x.val + a.getD j 0)%3, by omega⟩

theorem head : ∀ b x, glyph b x 0 = x := by decide

theorem tail : ∀ b x, glyph b x (width b - 1) = x := by decide

/-- The tenth letter distinguishes the two types at the left end.
The fourteenth letter from the end does the same at the right end. -/
theorem at_left : ∀ b c x, glyph b x 9 = glyph c x 9 → b = c := by decide

theorem at_right : ∀ b c x,
    glyph b x (width b - 14) = glyph c x (width c - 14) → b = c := by decide

def flag (m z x : Nat) := decide (x%m < z)

def edge (m z x : Nat) := 19*x + 4*(z*(x/m) + min (x%m) z)

def total (m z : Nat) := 19*m + 4*z

theorem step (s : Size m z) (x : Nat) :
    edge m z (x+1) = edge m z x + width (flag m z x) := by
  have := s.big
  have := s.few
  have hx := Nat.mod_lt x s.pos
  unfold edge width flag
  rw [Nat.add_div s.pos, Nat.div_eq_of_lt (by omega : 1<m),
    Nat.mod_eq_of_lt (by omega : 1<m), ← Nat.mod_add_mod x m 1]
  by_cases last : x%m+1 = m
  · rw [last,Nat.mod_self,ite_eq_left (by omega : m ≤ m),Nat.add_zero (x/m),Nat.mul_succ z]
    rw [ite_eq_right (by simp; omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : x%m+1<m),ite_eq_right (by omega : ¬m ≤ x%m+1)]
    simp only [Nat.add_zero, decide_eq_true_eq]
    split <;> omega

theorem period (s : Size m z) (x : Nat) :
    edge m z (x+m) = edge m z x + total m z := by
  unfold edge total
  rw [Nat.add_div_right x s.pos,Nat.add_mod_right,Nat.mul_succ]
  omega

theorem growth (s : Size m z) (x d : Nat) :
    edge m z x + 19*d ≤ edge m z (x+d) ∧ edge m z (x+d) ≤ edge m z x + 23*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,step s]
    have := widths (flag m z (x+d))
    omega

theorem edge_lt (s : Size m z) {x y : Nat} :
    edge m z x < edge m z y ↔ x < y := by
  constructor
  · intro h
    by_cases hy : y ≤ x
    · have := growth s y (x-y)
      rw [Nat.add_sub_of_le hy] at this
      omega
    omega
  · intro h
    have := growth s x (y-x)
    rw [Nat.add_sub_of_le (Nat.le_of_lt h)] at this
    omega

theorem locate (s : Size m z) (i : Nat) :
    ∃ x k, k < width (flag m z x) ∧ i = edge m z x + k := by
  induction i with
  | zero => exact ⟨0,0,by have := widths (flag m z 0);omega, by simp [edge]⟩
  | succ i ih =>
    obtain ⟨x,k,hk,hi⟩ := ih
    by_cases full : k+1 = width (flag m z x)
    · exact ⟨x+1,0,by have := widths (flag m z (x+1));omega,by rw [step s];omega⟩
    · exact ⟨x,k+1,by omega,by omega⟩

/-- A short arc between two long blocks stays inside the run of long blocks. -/
theorem long_run (s : Size m z) {x d p : Nat} (small : 2*p ≤ total m z)
    (eq : edge m z (x+d) = edge m z x + p)
    (hx : flag m z x = true) (hy : flag m z (x+d) = true) : p = 23*d := by
  have := s.big
  have := s.few
  have := growth s x d
  unfold total at small
  simp only [flag,decide_eq_true_eq] at hx hy
  have hi : x%m+d < m := by omega
  rw [← Nat.mod_add_mod x m d, Nat.mod_eq_of_lt hi] at hy
  unfold edge at eq
  rw [← Nat.mod_add_mod x m d, Nat.mod_eq_of_lt hi, Nat.add_div s.pos,
    Nat.div_eq_of_lt (by omega : d < m), Nat.mod_eq_of_lt (by omega : d < m),
    ite_eq_right (by omega : ¬m ≤ x%m+d), Nat.add_zero] at eq
  omega

noncomputable def image (s : Size m z) (w : Word) (i : Nat) : L :=
  let x := Classical.choose (locate s i)
  glyph (flag m z x) (w x) (i - edge m z x)

theorem read (s : Size m z) (w : Word) (x k : Nat) (hk : k < width (flag m z x)) :
    image s w (edge m z x+k) = glyph (flag m z x) (w x) k := by
  let i := edge m z x+k
  let y := Classical.choose (locate s i)
  have h : ∃ r, r < width (flag m z y) ∧ i = edge m z y+r :=
    Classical.choose_spec (locate s i)
  obtain ⟨r,hr,he⟩ := h
  have hxy : x < y+1 := (edge_lt s).mp (by rw [step s]; omega)
  have hyx : y < x+1 := (edge_lt s).mp (by rw [step s]; omega)
  change glyph (flag m z y) (w y) (i-edge m z y) = _
  rw [show y=x by omega, show i-edge m z x=k by omega]

theorem image_per (s : Size m z) {w : Word} (hw : Good m w) (i : Nat) :
    image s w (i+total m z) = image s w i := by
  obtain ⟨x,k,hk,hi⟩ := locate s i
  have hf : flag m z (x+m) = flag m z x := by simp [flag]
  rw [hi, show edge m z x + k + total m z = edge m z (x+m)+k by rw [period s];omega,
    read s w (x+m) k (by rw [hf];exact hk),read s w x k hk,hf,hw.per]

end Ternary
