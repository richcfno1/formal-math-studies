import Products.Chains

namespace Products
namespace Finite

variable {k B q p m H r : Nat} {w : Word (Fin k)} {L : List Nat}

def digit (B z i : Nat) := z / B^i % B

/-- Every position is covered by one of a finite set of packed double blocks.
    The coordinate inside this double block is fixed by the global phase. -/
def Cover (w : Word (Fin k)) (B q : Nat) (L : List Nat) : Prop :=
  ∀ x, ∃ v ∈ L, ∀ i ≤ q, digit B v (x%q+i) = (w (x+i)).val

def encode (w : Word (Fin k)) (B x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (w x).val+B*encode w B (x+1) n

theorem congr {x y n : Nat} (h : ∀ i < n, w (x+i) = w (y+i)) :
    encode w B x n = encode w B y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [encode,encode,ih (x:=x+1) (y:=y+1),show w x = w y from h 0 (by omega)]
    intro i hi
    simpa only [Nat.add_assoc] using h (1+i) (by omega)

private theorem modrec (v B n : Nat) :
    v % B^(n+1) = v%B + B*(v/B%B^n) := by
  rw [Nat.pow_succ',← Nat.mod_mul_right_div_self]
  have h := Nat.mod_add_div (v % (B * B^n)) B
  rw [Nat.mod_mul_right_mod] at h
  exact h.symm

private theorem packed {x n z : Nat}
    (h : ∀ i < n, digit B z i = (w (x+i)).val) :
    z%B^n = encode w B x n := by
  induction n generalizing x z with
  | zero => simp [encode,Nat.mod_one]
  | succ n ih =>
    have h0 := h 0 (by omega)
    simp [digit] at h0
    rw [modrec,h0,encode,ih (x:=x+1) (z:=z/B)]
    intro i hi
    simpa only [digit,Nat.pow_succ',Nat.div_div_eq_div_mul,Nat.add_assoc,
      Nat.add_comm 1 i] using h (i+1) (by omega)

theorem extract {x n v : Nat} (hn : n ≤ q+1)
    (hv : ∀ i ≤ q, digit B v (x%q+i) = (w (x+i)).val) :
    v / B^(x%q) % B^n = encode w B x n := by
  apply packed
  intro i hi
  simpa only [digit,Nat.div_div_eq_div_mul,Nat.pow_add] using hv i (by omega)

def syncCheck (B q H r : Nat) (L : List Nat) (label : Nat → Nat) : Bool :=
  L.all fun v => (List.range q).all fun i =>
    label (v / B^i % B^H) == i%r

theorem syncOfCheck {label : Nat → Nat} (c : Cover w B q L)
    (hq : 0 < q) (hh : H ≤ q+1) (hr : r ∣ q)
    (ok : syncCheck B q H r L label = true) : Sync w r H := by
  have key (x : Nat) : label (encode w B x H) = x%r := by
    obtain ⟨v,hv,h⟩ := c x
    have check := List.all_eq_true.mp (List.all_eq_true.mp ok v hv) (x%q)
      (List.mem_range.mpr (Nat.mod_lt x hq))
    rw [← extract hh h,← Nat.mod_mod_of_dvd x hr]
    exact eq_of_beq check
  intro x y eq
  rw [← key x,← key y,congr eq]

/-- A sparse bit table over-approximates the set of length-(p+1) factors
    with equal endpoints. Collisions in the bit table can only make the check harder. -/
structure Table where
  slots : Nat
  mask : Nat

def seen (T : Table) (v : Nat) := (T.mask / 2^(v%T.slots))%2 == 1

def rotate (B p z : Nat) := z/B + (z/B%B)*B^p

def breaks (B p : Nat) (T : Table) : Nat → Nat → Bool
  | 0, _ => false
  | i+1, z => !seen T (rotate B p z) || breaks B p T i (rotate B p z)

def test (B p m : Nat) (T : Table) (v : Nat) :=
  (v%B != v/B^p%B) || (seen T (v%B^(p+1)) && breaks B p T m (v%B^(p+1)))

def passes (B q p m : Nat) (L : List Nat) (T : Table) :=
  L.all fun v => (List.range q).all fun i => test B p m T (v/B^i)

private theorem last (w : Word (Fin k)) (B x n : Nat) :
    encode w B x (n+1) = encode w B x n + (w (x+n)).val * B^n := by
  induction n generalizing x with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,ih (x+1),encode,Nat.mul_add,Nat.add_assoc,
      Nat.pow_succ',Nat.add_comm 1 n,Nat.add_assoc _ (B * encode w B (x+1) n)]
    rw [Nat.mul_left_comm]

private theorem next {x y : Nat} (hk : k ≤ B) (hp : 0 < p)
    (h : ∀ i < p, w (x+1+i) = w (y+i)) (hy : w y = w (y+p)) :
    rotate B p (encode w B x (p+1)) = encode w B y (p+1) := by
  have hb : 0 < B := by have := (w x).isLt; omega
  have hv : encode w B x (p+1)/B = encode w B y p := by
    rw [encode,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt (by omega : (w x).val < B),
      Nat.zero_add,congr h]
  have hs : encode w B y p % B = (w y).val := by
    cases p with
    | zero => omega
    | succ n => rw [encode,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  unfold rotate
  rw [hv,hs,last w B y p,hy]

theorem excluded {T : Table} (c : Cover w B q L) (hk : k ≤ B)
    (hp : 0 < p) (pq : p ≤ q)
    (valid : passes B q p m L T = true) (s : Chain w p m) : False := by
  let z i := encode w B (s.atPos i) (p+1)
  have hit (i : Nat) (hi : i ≤ m) : seen T (z i) = true ∧ breaks B p T m (z i) = true := by
    obtain ⟨v,hv,h⟩ := c (s.atPos i)
    have ok := List.all_eq_true.mp (List.all_eq_true.mp valid v hv) (s.atPos i%q)
      (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    let a := v/B^(s.atPos i%q)
    have ha : a%B = a/B^p%B := by
      have h0 := h 0 (by omega)
      have h1 := h p pq
      rw [← s.edge i hi] at h1
      simpa only [a,digit,Nat.add_zero,Nat.div_div_eq_div_mul,Nat.pow_add] using h0.trans h1.symm
    change test B p m T a = true at ok
    unfold test at ok
    have eq : a%B^(p+1) = z i := extract (by omega) h
    rw [ha,eq] at ok
    simpa using ok
  have go : ∀ n i, i+n ≤ m → breaks B p T n (z i) = true → False := by
    intro n
    induction n with
    | zero => intro i hi h; contradiction
    | succ n ih =>
      intro i hi h
      have eq : rotate B p (z i) = z (i+1) := by
        apply next hk hp _ (s.edge _ (by omega))
        intro j hj
        rw [Nat.add_assoc]
        exact s.link i 1 j (by omega) (by omega)
      rw [breaks,eq,(hit (i+1) (by omega)).1] at h
      exact ih (i+1) (by omega) h
  exact go m 0 (by omega) (hit 0 (by omega)).2

end Finite
end Products
