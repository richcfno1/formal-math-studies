import Products.Chains

namespace Products
namespace Chain

variable {α β : Type} {w : Word α} {f : α → Nat → β}
variable {q p m a b : Nat}

/-- Decode overlapping windows at offsets a and a+e.
    Leading partial blocks agree by the suffix test, all others by the prefix test. -/
private theorem pair (s : Chain (image w f q) (p*q) m) (mk : Marker f q a b)
    (i j e z : Nat) (hp : j < p) (hz : j+z ≤ p) (he : a+e ≤ b)
    (hi : i+(j*q+e) ≤ m) (x : s.atPos i % q = a)
    (y : s.atPos (i+(j*q+e)) % q = a+e) :
    w (s.atPos i / q + (j+z)) = w (s.atPos (i+(j*q+e)) / q + z) := by
  have hab := mk.lo
  have hb := mk.hi
  have hq : 0 < q := by omega
  let u := s.atPos i
  let v := s.atPos (i+(j*q+e))
  have h1 : u/q*q+a = u := by rw [← x]; exact base u q
  have h2 : v/q*q+(a+e) = v := by rw [← y]; exact base v q
  have agree (t : Nat) (ht : t < q) (hl : a+e ≤ z*q+t)
      (hu : (j+z)*q+t ≤ p*q+a) :
      f (w (u/q+(j+z))) t = f (w (v/q+z)) t := by
    let r := z*q+t-(a+e)
    rw [← image_at w f ht, ← image_at w f ht]
    rw [Nat.add_mul j] at hu
    have s1 : (u/q+(j+z))*q+t = u + (j*q+e+r) := by
      rw [Nat.add_mul,Nat.add_mul]
      omega
    have s2 : (v/q+z)*q+t = v+r := by rw [Nat.add_mul]; omega
    rw [s1,s2]
    exact s.link i (j*q+e) r hi (by omega)
  by_cases h : z = 0
  · apply mk.right
    intro t ht ht'
    apply agree _ ht' (by omega)
    have hlt := Nat.mul_le_mul_right q (show j+z+1 ≤ p by omega)
    rw [Nat.add_mul,Nat.one_mul] at hlt
    omega
  · apply mk.left
    intro t ht
    have hZ := Nat.mul_le_mul_right q (show 1 ≤ z by omega)
    rw [Nat.one_mul] at hZ
    have := Nat.mul_le_mul_right q hz
    exact agree t (by omega) (by omega) (by omega)

/-- A complete distinguishing subinterval of coincident endpoint letters
    suffices, even when no single target letter determines the source. -/
private theorem same (s : Chain (image w f q) (p*q) m) (mk : Marker f q a b)
    (hp : 0 < p) (i : Nat) (hi : i+(b-a) ≤ m)
    (ph : ∀ e, a+e ≤ b → s.atPos (i+e) % q = a+e) :
    w (s.atPos i / q) = w (s.atPos i / q + p) := by
  have hab := mk.lo
  have hb := mk.hi
  have hx : s.atPos i % q = a := ph 0 (by omega)
  apply mk.middle
  intro t ht ht'
  let e := t-a
  have hy := ph e (by omega)
  let v := s.atPos (i+e)
  have eq (z : Nat) (hz : z ≤ p) : w (s.atPos i/q+z) = w (v/q+z) := by
    have H := s.pair mk i 0 e z hp (by omega) (by omega) (by rw [Nat.zero_mul]; omega)
      hx (by rw [Nat.zero_mul,Nat.zero_add]; exact hy)
    simpa only [Nat.zero_mul,Nat.zero_add,v] using H
  have edge : image w f q v = image w f q (v+p*q) := s.edge (i+e) (by omega)
  have bv : v/q*q+t = v := by
    rw [show t = a+e by omega,← hy]
    exact base v q
  have bv' : (v/q+p)*q+t = v+p*q := by rw [Nat.add_mul]; omega
  have htq : t < q := by omega
  have h0 := eq 0 (by omega)
  rw [Nat.add_zero,Nat.add_zero] at h0
  rw [h0,eq p (by omega),← image_at w f htq,← image_at w f htq,bv,bv']
  exact edge

/-- Select every q-th window, starting r positions into the target chain. -/
def decode {H : Nat} (s : Chain (image w f q) (p*q) m)
    (syn : Sync (image w f q) q H) (room : m+H ≤ p*q+1)
    (mk : Marker f q a b) (r n : Nat) (hn : n < p)
    (len : r+n*q+(b-a) ≤ m) (phase0 : (s.atPos 0+r)%q = a) : Chain w p n := by
  have hab := mk.lo
  have hb := mk.hi
  have phases (i : Nat) (hi : i ≤ n) (e : Nat) (he : a+e ≤ b) :
      s.atPos (r+i*q+e) % q = a+e := by
    have := Nat.mul_le_mul_right q hi
    rw [s.phase syn room _ (by omega),
      show s.atPos 0+(r+i*q+e) = ((s.atPos 0+r)+i*q)+e by omega,
      Nat.add_mod,Nat.add_mul_mod_self_right,phase0,
      Nat.mod_eq_of_lt (by omega : e < q),Nat.mod_eq_of_lt (by omega : a+e < q)]
  refine ⟨fun i => s.atPos (r+i*q) / q,?_,?_⟩
  · intro i hi
    have := Nat.mul_le_mul_right q hi
    exact s.same mk (by omega) _ (by omega) (phases i hi)
  · intro i j z hj hz
    have h := Nat.mul_le_mul_right q hj
    rw [Nat.add_mul] at h
    have pair := s.pair mk (r+i*q) j 0 z (by omega) hz (by omega) (by omega)
      (phases i (by omega) 0 (by omega)) (by
        rw [show r+i*q+(j*q+0) = r+(i+j)*q+0 by rw [Nat.add_mul]; omega]
        exact phases (i+j) hj 0 (by omega))
    rw [show r+i*q+(j*q+0) = r+(i+j)*q by rw [Nat.add_mul]; omega] at pair
    exact pair

end Chain
end Products
