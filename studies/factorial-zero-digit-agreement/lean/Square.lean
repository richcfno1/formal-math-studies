import Prefix
import Mathlib.Data.Nat.Squarefree
namespace Trail
noncomputable section
open Nat
variable {b p q n k : ℕ}

def Largest (b p : ℕ) := p ∈ b.primeFactors ∧ ∀ q ∈ b.primeFactors, q ≤ p

theorem largest_den (hs : Squarefree b) (hp : Largest b p) : L b = p-1 := by
  have e (q : ℕ) (hq : q ∈ b.primeFactors) : loss b q = q-1 := by
    obtain ⟨h,d,_⟩ := mem_primeFactors.mp hq
    rw [loss,factorization_eq_one_of_squarefree hs h d,mul_one]
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    rw [e q hq]
    exact Nat.sub_le_sub_right (hp.2 _ hq) _
  · exact (e p hp.1).symm.le.trans (bounded hp.1)

theorem anti (hp : p.Prime) (hq : q.Prime) (hle : q≤p) (n : ℕ) :
    n.factorial.factorization p ≤ n.factorial.factorization q := by
  let t := log p n+log q n+1
  rw [factorization_factorial hp (show log p n<t by unfold t;omega),
    factorization_factorial hq (show log q n<t by unfold t;omega)]
  exact Finset.sum_le_sum (fun i _ => Nat.div_le_div_left (Nat.pow_le_pow_left hle i)
    (by have := hq.pos;positivity))

theorem square_exact (hb : 1<b) (hs : Squarefree b) (hp : Largest b p) (n : ℕ) :
    Z b n = n.factorial.factorization p := by
  have h := (mem_primeFactors.mp hp.1).1
  have reduce (t : ℕ) : t ≤ Z b n ↔ ∀ q ∈ b.primeFactors, t≤n.factorial.factorization q := by
    rw [criterion hb]
    apply forall_congr'
    intro q
    apply forall_congr'
    intro hq
    obtain ⟨u,v,_⟩ := mem_primeFactors.mp hq
    rw [loss,factorization_eq_one_of_squarefree hs u v,mul_one,
      ←mul_le_mul_iff_right₀ (show 0<q-1 by have := u.two_le;omega) (b:=t),
      ←Nat.add_le_add_iff_right (n:=σ q n) (m:=(q-1)*t) (k:=(q-1)*n.factorial.factorization q),
      legendre u]
  exact le_antisymm ((reduce _).mp le_rfl p hp.1)
    ((reduce _).mpr fun q hq => anti h (mem_primeFactors.mp hq).1 (hp.2 q hq) n)

theorem gap (hb : 1<b) (hs : Squarefree b) (hp : Largest b p) (k : ℕ) :
    α b k = (σ p (b^k)-1)/(p-1) := by
  have h := (mem_primeFactors.mp hp.1).1
  have e : (p-1)*Z b (b^k) + σ p (b^k) = b^k := by
    rw [square_exact hb hs hp];exact legendre h
  have a := σ_pos h.one_lt (show 0<b^k by positivity)
  unfold α trunc
  rw [largest_den hs hp,show b^k-1 = σ p (b^k)-1+(p-1)*Z b (b^k) by omega,
    Nat.add_mul_div_left _ _ (show 0<p-1 by have := h.two_le;omega),
    Nat.add_sub_cancel]

theorem gap_test (hb : 1<b) (hs : Squarefree b) (hp : Largest b p) (k : ℕ) :
    η b k ≤ len b k ↔ σ p (b^k) ≤ b^(len b k)*(p-1) := by
  have h := (mem_primeFactors.mp hp.1).1
  have a := σ_pos h.one_lt (show 0<b^k by positivity)
  unfold η
  rw [gap hb hs hp]
  change (b.digits _).length ≤ _ ↔ _
  rw [digits_length_le_iff hb,Nat.div_lt_iff_lt_mul (show 0<p-1 by have := h.two_le;omega)]
  omega

end
end Trail
