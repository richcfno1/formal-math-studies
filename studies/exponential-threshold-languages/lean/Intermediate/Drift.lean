import Intermediate.Compression

/-!
# Short motions of one letter in a Pansiot state

With no consecutive zero bits, a letter visits the hidden slot at most twice
during a trip around the slots. In at most a steps its displacement differs
from the nominal rotation by at most one. Three such intervals suffice here.
-/
namespace Variable.Table
open Uniform

variable {a m : Nat} {u : Bits} {s : States}

private theorem leave (ha : 16 ≤ a) (tr : Loop a m u s) (i d : Nat)
    (bit : u i = true) (pos : 0 < d) (len : d ≤ a) :
    s (i+d) (a-d) = s i a := by
  rw [show i+d = i+1+(d-1) by omega,tr.advance (i+1) (d-1) (a-d) (by omega),
    show a-d+(d-1) = a-1 by omega,tr.step _ _ (by omega)]
  simp [tau,bit,show a-1+1 = a by omega,show a-1 < a by omega]

private theorem hidden (ha : 16 ≤ a) (tr : Loop a m u s) (law : Law u)
    (i d : Nat) (len : d ≤ a) :
    ∃ y, y ≤ a ∧ a ≤ y+d ∧ y+d ≤ a+1 ∧ s (i+d) y = s i a := by
  by_cases zero : d=0
  · subst d
    exact ⟨a,by omega,by omega,by omega,rfl⟩
  cases h : u i with
  | true => exact ⟨a-d,by omega,by omega,by omega,leave ha tr i d h (by omega) len⟩
  | false =>
    have rest : s (i+1) a = s i a := by rw [tr.step _ _ (by omega)]; simp [tau,h,show ¬a+1<a by omega]
    by_cases one : d=1
    · subst d
      exact ⟨a,by omega,by omega,by omega,rest⟩
    have nextBit : u (i+1) = true := by simpa [h] using (law i).1
    refine ⟨a-(d-1),by omega,by omega,by omega,?_⟩
    rw [show i+d=i+1+(d-1) by omega,leave ha tr _ _ nextBit (by omega) (by omega),rest]

private theorem front (ha : 16 ≤ a) (tr : Loop a m u s) (law : Law u)
    (i d : Nat) (pos : 0 < d) (len : d ≤ a) :
    ∃ y, y ≤ a ∧ a ≤ y+d ∧ y+d ≤ a+2 ∧ s (i+d) y = s i 0 := by
  cases bit : u i with
  | true =>
    obtain ⟨y,hy,lo,hi,eq⟩ := hidden ha tr law (i+1) (d-1) (by omega)
    refine ⟨y,hy,by omega,by omega,?_⟩
    rw [show i+d=i+1+(d-1) by omega,eq,tr.step _ _ (by omega)]
    simp [tau,bit,show ¬a+1<a by omega]
  | false =>
    refine ⟨a-d,by omega,by omega,by omega,?_⟩
    rw [show i+d=i+1+(d-1) by omega,tr.advance (i+1) (d-1) (a-d) (by omega),
      show a-d+(d-1)=a-1 by omega,tr.step _ _ (by omega)]
    simp [tau,bit,show a-1+1 = a by omega,show a-1 < a by omega]

private theorem piece (ha : 16 ≤ a) (tr : Loop a m u s) (law : Law u)
    (i d x : Nat) (len : d ≤ a) (hx : x ≤ a) :
    ∃ y r k : Nat, y ≤ a ∧ r ≤ 2 ∧ y+d+r=x+1+(a+1)*k ∧ s (i+d) y = s i x := by
  by_cases hid : x=a
  · subst x
    obtain ⟨y,hy,lo,hi,eq⟩ := hidden ha tr law i d len
    exact ⟨y,a+1-(y+d),0,hy,by omega,by omega,eq⟩
  by_cases stay : d ≤ x
  · refine ⟨x-d,1,0,by omega,by omega,by omega,?_⟩
    rw [tr.advance i d (x-d) (by omega),show x-d+d=x by omega]
  obtain ⟨y,hy,lo,hi,eq⟩ := front ha tr law (i+x) (d-x) (by omega) (by omega)
  refine ⟨y,a+2-(y+(d-x)),1,hy,by omega,by rw [Nat.mul_one]; omega,?_⟩
  rw [show i+d=i+x+(d-x) by omega,eq,tr.advance i x 0 (by omega),Nat.zero_add]

theorem drift (ha : 16 ≤ a) (tr : Loop a m u s) (law : Law u)
    (i D x y : Nat) (hi : D ≤ 2*a+6) (hx : x ≤ a) (hy : y ≤ a)
    (he : s i x = s (i+D) y) :
    ∃ t : Nat, t ≤ 6 ∧ (x+3) % (a+1) = (y+D+t) % (a+1) := by
  let d := D/3
  obtain ⟨v₁,r₁,k₁,h₁,g₁,e₁,s₁⟩ := piece ha tr law i d x (by unfold d; omega) hx
  obtain ⟨v₂,r₂,k₂,h₂,g₂,e₂,s₂⟩ := piece ha tr law (i+d) d v₁ (by unfold d; omega) h₁
  obtain ⟨v₃,r₃,k₃,h₃,g₃,e₃,s₃⟩ := piece ha tr law (i+d+d) (D-2*d) v₂ (by unfold d; omega) h₂
  rw [show i+d+d+(D-2*d)=i+D by unfold d; omega,s₂,s₁,he] at s₃
  have hy' := (tr.bij _).inj _ _ h₃ hy s₃
  refine ⟨r₁+r₂+r₃,by omega,?_⟩
  have eq : y+D+(r₁+r₂+r₃)=x+3+(a+1)*(k₁+k₂+k₃) := by
    rw [Nat.mul_add,Nat.mul_add]
    unfold d at *
    omega
  rw [eq,Nat.add_mul_mod_self_left]

theorem no_three {c : Table} (ha : 16 ≤ c.a) (hd : c.d = c.a) (he : c.e = 1)
    (tr : Loop c.a m u s) (safe : c.Safe m s) (i D x : Nat) (hD : 0 < D)
    (hi : D ≤ 2*c.a+6) (hm : D < m) (hx : x+2 < c.a)
    (eq : ∀ j, j < 3 → s i (x+j) = s (i+D) (x+j)) : False := by
  apply safe (i+x) D hD hm
  intro j hj
  rw [hd,he,Nat.one_mul] at hj
  have size : D/c.a < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  rw [Nat.add_assoc i x j,show i+x+D+j=i+D+(x+j) by omega,
    tr.at_slot _ _ (by omega),tr.at_slot _ _ (by omega)]
  exact eq j (by omega)

end Variable.Table
