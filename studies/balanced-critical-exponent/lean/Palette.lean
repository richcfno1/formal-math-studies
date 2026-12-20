import Clock

namespace Balance

open Finset
open scoped Classical
noncomputable section

/-- The ordinary letter stream alternates cycles of lengths n+1 and n.
The colour classes are residues of the stream index itself. -/
structure Palette where
  n : ℕ
  a : ℕ
  hn : 4 ≤ n
  ha : 2 ≤ a

namespace Palette
variable (g : Palette)

def d := g.a + (2*g.n+1)
def D := g.d - 2
def M := 2*g.n*(g.n+1)
def stride (j : ℕ) := if j % 2 = 0 then 2*(g.n+1) else 2*g.n

theorem stride_min (j : ℕ) : 2*g.n ≤ g.stride j := by
  unfold stride; split <;> omega

theorem stride_pos (j : ℕ) : 0 < g.stride j := by
  have := g.stride_min j
  have := g.hn
  omega

theorem stride_even (j : ℕ) : 2 ∣ g.stride j := by
  unfold stride; split <;> simp

theorem ordinary (j : ℕ) : j % g.stride j < 2*g.n+1 := by
  have h := Nat.mod_lt j (g.stride_pos j)
  have z := Nat.mod_mod_of_dvd j (g.stride_even j)
  unfold stride at *
  split at h <;> split at z <;> split <;> omega

theorem stride_eq {i j : ℕ} (h : i % 2 = j % 2) :
    g.stride i = g.stride j := by
  simp only [stride,h]

theorem ord_iff (i j : ℕ) : i % g.stride i = j ↔ i % g.stride j = j := by
  constructor
  · intro h
    have e := Nat.mod_mod_of_dvd i (g.stride_even i)
    rw [h] at e
    rw [g.stride_eq e,h]
  · intro h
    have e := Nat.mod_mod_of_dvd i (g.stride_even j)
    rw [h] at e
    rw [← g.stride_eq e,h]

def value (c : Clock) (i : ℕ) : ℕ :=
  if c.tick i then c.A i % g.a else g.a + c.B i % g.stride (c.B i)

def word (c : Clock) : Word g.d := fun i =>
  ⟨g.value c i, by
    unfold value d
    split
    · have := Nat.mod_lt (c.A i) (show 0 < g.a by have := g.ha; omega)
      omega
    · have := g.ordinary (c.B i)
      omega⟩

theorem residue_A (c : Clock) (i : ℕ) {k : Fin g.d} (h : k.val < g.a) :
    g.word c i = k ↔ c.A (i+1) = c.A i + 1 ∧ c.A i % g.a = k.val := by
  rw [Fin.ext_iff]
  change g.value c i = _ ↔ c.tick i ∧ _
  unfold value
  split <;> simp_all
  omega

theorem residue_B (c : Clock) (i : ℕ) {k : Fin g.d} (h : g.a ≤ k.val) :
    g.word c i = k ↔ c.B (i+1) = c.B i + 1 ∧
      c.B i % g.stride (k.val - g.a) = k.val - g.a := by
  rw [Fin.ext_iff]
  change g.value c i = _ ↔ _
  unfold value
  rw [← g.ord_iff]
  have := Nat.mod_lt (c.A i) (show 0 < g.a by have := g.ha; omega)
  rcases c.step i with ⟨e,t⟩ | ⟨e,_,t⟩
  · rw [ite_eq_left e]
    omega
  · rw [ite_eq_right e]
    omega

end Palette

theorem quotient_step (m x j : ℕ) (h : j < m) :
    (x+1+(m-1-j))/m = (x+(m-1-j))/m + if x%m=j then 1 else 0 := by
  rw [show x+1+(m-1-j)=x+(m-1-j)+1 by omega,Nat.succ_div]
  have e : m ∣ x+(m-1-j)+1 ↔ x % m=j := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have r : (j+(m-1-j+1)) % m = 0 := by
      rw [show j + (m-1-j+1)=m by omega,Nat.mod_self]
    rw [Nat.add_assoc,← r]
    constructor
    · intro z
      exact Eq.trans (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (m-1-j+1)) z :
        x % m = j % m) (Nat.mod_eq_of_lt h)
    · intro z
      rw [← Nat.mod_add_mod x m,z,← Nat.mod_add_mod j m,Nat.mod_eq_of_lt h]
  simp only [e]

theorem count_residue {d : ℕ} (w : Word d) (k : Fin d) (f : ℕ → ℕ) (m j : ℕ)
    (h : j < m) (step : ∀ i, f (i+1) = f i ∨ f (i+1) = f i+1)
    (ok : ∀ i, w i = k ↔ f (i+1) = f i+1 ∧ f i % m = j) (i n : ℕ) :
    num w k i n + (f i+(m-1-j))/m = (f (i+n)+(m-1-j))/m := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    rw [num,Nat.add_right_comm,ih,← Nat.add_assoc]
    rcases step (i+n) with e|e
    · simp [ok,e]
    · rw [e,quotient_step _ _ _ h]
      simp [ok,e]

theorem count_near {d : ℕ} (w : Word d) (k : Fin d) (f : ℕ → ℕ) (m j : ℕ)
    (h : j < m) (step : ∀ i, f (i+1) = f i ∨ f (i+1) = f i+1)
    (ok : ∀ i, w i = k ↔ f (i+1) = f i+1 ∧ f i % m = j) (i t n : ℕ)
    (bound : f (i+n) + f t ≤ f (t+n) + f i + 1) :
    num w k i n ≤ num w k t n + 1 := by
  have hm : 0 < m := by omega
  have formula (p : ℕ) :
      m * num w k p n + (f (p+n)+(m-1-j))%m + f p =
        f (p+n) + (f p+(m-1-j))%m := by
    have z := congrArg (m * ·) (count_residue w k f m j h step ok p n)
    rw [Nat.mul_add] at z
    have := Nat.mod_add_div (f p+(m-1-j)) m
    have := Nat.mod_add_div (f (p+n)+(m-1-j)) m
    omega
  by_contra! bad
  have z := Nat.mul_le_mul_left m bad
  simp only [Nat.mul_add,Nat.mul_one,Nat.succ_eq_add_one] at z
  have := Nat.mod_lt (f i+(m-1-j)) hm
  have := Nat.mod_lt (f (t+n)+(m-1-j)) hm
  have := formula i
  have := formula t
  omega

theorem Palette.balanced (g : Palette) (c : Clock) : Balanced (g.word c) := by
  intro k i t n
  rcases lt_or_ge k.val g.a with h|h
  · refine count_near _ _ c.A g.a k.val h (fun j => ?_)
      (fun j => g.residue_A c j h) i t n ?_
    · rcases c.step j with ⟨e,_⟩|⟨_,e,_⟩
      · exact Or.inr e
      · exact Or.inl e
    have := c.near i t n
    have := c.da_add i n
    have := c.da_add t n
    omega
  · have l : k.val - g.a < g.stride (k.val - g.a) := by
      have z := k.isLt
      unfold Palette.d at z
      unfold Palette.stride
      split <;> omega
    refine count_near _ _ c.B _ _ l (fun j => ?_) (fun j => g.residue_B c j h) i t n ?_
    · rcases c.step j with ⟨_,e⟩|⟨_,_,e⟩
      · exact Or.inl e
      · exact Or.inr e
    have := c.near t i n
    have := c.da_db i n
    have := c.da_db t n
    have := c.db_add i n
    have := c.db_add t n
    omega

end
end Balance
