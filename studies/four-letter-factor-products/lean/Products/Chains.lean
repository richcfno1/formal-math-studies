import Std

namespace Products

abbrev Word (α : Type) := Nat → α

/-- m+1 consecutive cyclic positions. Each length-(p+1) factor occurs
    somewhere in w. The occurrences need not be consecutive in w. -/
structure Chain {α : Type} (w : Word α) (p m : Nat) where
  atPos : Nat → Nat
  edge : ∀ i ≤ m, w (atPos i) = w (atPos i+p)
  link : ∀ i j d, i+j ≤ m → j+d ≤ p →
    w (atPos i + (j+d)) = w (atPos (i+j)+d)

abbrev Sync {α : Type} (w : Word α) (q h : Nat) :=
  ∀ x y, (∀ i < h, w (x+i) = w (y+i)) → x%q = y%q

namespace Chain
variable {α : Type} {w : Word α} {p m q h : Nat}

theorem phase (s : Chain w p m) (syn : Sync w q h)
    (room : m+h ≤ p+1) (i : Nat) (hi : i ≤ m) :
    s.atPos i % q = (s.atPos 0 + i) % q := by
  apply syn
  intro j hj
  simpa only [Nat.add_assoc,Nat.zero_add] using (s.link 0 i j (by omega) (by omega)).symm

theorem aligned (s : Chain w p m) (syn : Sync w q h) (hq : 0 < q)
    (room : m+h ≤ p+1) (hm : h ≤ m+1) (mp : m ≤ p) : p % q = 0 := by
  have endEq : (s.atPos m+(p-m)) % q = s.atPos 0 % q := by
    apply syn
    intro d hd
    have first := s.link 0 d 0 (by omega) (by omega)
    have last := s.link d (m-d) (p-m+d) (by omega) (by omega)
    rw [show m-d+(p-m+d) = p by omega, Nat.add_sub_of_le (by omega : d ≤ m)] at last
    simp only [Nat.zero_add,Nat.add_zero] at first
    rw [Nat.add_assoc]
    exact last.symm.trans ((s.edge d (by omega)).symm.trans first.symm)
  have eq : (s.atPos 0+p) % q = s.atPos 0 % q := by
    rw [show s.atPos 0+p = (s.atPos 0 + m)+(p-m) by omega,
      Nat.add_mod,← s.phase syn room m (by omega),← Nat.add_mod]
    exact endEq
  have h1 := Nat.mod_lt (s.atPos 0) hq
  have h2 := Nat.mod_lt p hq
  rw [Nat.add_mod] at eq
  by_cases hh : s.atPos 0 % q + p % q < q
  · rw [Nat.mod_eq_of_lt hh] at eq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : s.atPos 0 % q + p % q ≥ q),
      Nat.mod_eq_of_lt (by omega : s.atPos 0 % q + p % q - q < q)] at eq
    omega

end Chain

def image {α β : Type} (w : Word α) (f : α → Nat → β) (q : Nat) : Word β :=
  fun i => f (w (i/q)) (i%q)

variable {α β : Type} {w : Word α} {f : α → Nat → β} {q : Nat}

theorem image_at (w : Word α) (f : α → Nat → β) {k : Nat} (hk : k < q) (i : Nat) :
    image w f q (i*q+k) = f (w i) k := by
  have hq : 0 < q := by omega
  unfold image
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ hq,
    Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hk,Nat.zero_add]

theorem base (x q : Nat) : x/q*q + x%q = x := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod x q

/-- Prefix, suffix and interior each determine the source symbol. -/
structure Marker (f : α → Nat → β) (q a b : Nat) : Prop where
  lo : a ≤ b
  hi : b < q
  left : ∀ x y, (∀ i ≤ a, f x i = f y i) → x = y
  right : ∀ x y, (∀ i, b ≤ i → i < q → f x i = f y i) → x = y
  middle : ∀ x y, (∀ i, a ≤ i → i ≤ b → f x i = f y i) → x = y

end Products
