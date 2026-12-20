import Construction

noncomputable section
namespace Ballot
open Finset Filter Topology

/-- The Lucasnomial of the identity sequence, using the descending product
in the numerator and 1...n in the denominator. -/
def identityNomial (m n : ℕ) : ℕ :=
  (∏ i ∈ range n, (m-i)) / n.factorial

theorem identity_eq (m n : ℕ) : identityNomial m n = m.choose n := by
  rw [identityNomial,← Nat.descFactorial_eq_prod_range,← Nat.choose_eq_descFactorial_div_factorial]

/-- Ballot's D_{I,a,t}, restricted to strictly positive subscripts of I. -/
def D (a : ℕ) (t : ℤ) : Set ℕ :=
  {n | 0 < n ∧ 0 < ((a:ℤ)-1)*n+t ∧ ((a:ℤ)-1)*n+t ∣ (identityNomial (a*n) n : ℤ)}

theorem strengthened (b h A k : ℕ) (hb : 0 < b) (hh : 0 < h) (ha : 2 ≤ A) :
    {n : ℕ | 0 < n ∧ k < b*n ∧ (A-1).factorial*((b+k)*h) ∣ n+1 ∧
      ∀ a : ℕ, 2 ≤ a → a ≤ A → h*(b*n-k) ∣ (a*n).choose n}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨n,hn,hk,hf,hd⟩ := prescribed hb hh (u:=A-1) (by omega) k N
  exact ⟨n,⟨by omega,hk,hf,fun a h₁ h₂ => hd a h₁ (by omega)⟩,hn⟩

theorem conjecture_nat (a k : ℕ) (ha : 2 ≤ a) :
    {n : ℕ | 0 < n ∧ k < (a-1)*n ∧ (a-1)*n-k ∣ (a*n).choose n}.Infinite := by
  apply Set.Infinite.mono _ (strengthened (a-1) 1 a k (by omega) (by decide) ha)
  rintro n ⟨hn,hk,_,h⟩
  exact ⟨hn,hk,by simpa only [one_mul] using h a ha le_rfl⟩

theorem conjecture (a k : ℕ) (ha : 2 ≤ a) : (D a (-(k:ℤ))).Infinite := by
  apply Set.Infinite.mono _ (conjecture_nat a k ha)
  rintro n ⟨hn,hk,h⟩
  have he : ((a:ℤ)-1)*n + -(k:ℤ) = (((a-1)*n-k : ℕ):ℤ) := by
    rw [Nat.cast_sub hk.le,Nat.cast_mul,Nat.cast_sub (show 1 ≤ a by omega),Nat.cast_one,
      sub_eq_add_neg _ (k:ℤ)]
  refine ⟨hn,?_,?_⟩
  · rw [he]
    exact_mod_cast (Nat.sub_pos_of_lt hk)
  · rw [he,identity_eq]
    exact_mod_cast h

end Ballot
