import Decode
namespace Twins
open Finset
variable {r M L i t E : ℕ} {u : ℕ → Bool} {X : Input r M}

theorem room (g : r=86016*t) (ht : 0<t) (hM : M=2^E) (hE : 700000≤E) :
    2^(6*r) * (2*M)^(r-t-1) < M^(r-1) := by
  rw [mul_pow,←mul_assoc,←pow_add]
  have a : 2^(6*r+(r-t-1)) < M^t := by
    rw [hM,←pow_mul]
    have := Nat.mul_le_mul_right t hE
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have pos : 0<M := by rw [hM]; exact Nat.two_pow_pos _
  have b := Nat.mul_lt_mul_of_pos_right a (pow_pos pos (r-t-1))
  rw [← pow_add,show t+(r-t-1)=r-1 by omega] at b
  exact b

/-- For these inputs, every run graph has linear deficit. -/
theorem hard_inputs (t : ℕ) (ht : 0<t) (hM : M=2^E) (hE : 700000≤E) :
    ∃ (u : ℕ → Bool) (X : Input (86016*t) M), ∀ q : Record u X, t ≤ q.P.card := by
  obtain ⟨u,h⟩ := code_exists (show 0<192*t by omega)
  have b : 0<M := by rw [hM]; exact Nat.two_pow_pos _
  obtain ⟨X,g⟩ := insufficient u b (room rfl ht hM hE)
  refine ⟨u,X,?_⟩
  intro q
  have d := (g q).trans_le q.short
  have e : 86016*t = 7*(64*(192*t)) := by omega
  have aux : ∀ r, r=7*(64*(192*t)) → ∀ X' : Input r M, ∀ q' : Record u X',
      64*(192*t) + 24*q'.c.k < 63*(192*t) + 24*r + 120 + q'.P.card := by
    intro r' hr Y v
    subst r'
    exact sparse h v.away
  have f := aux _ e X q
  omega

end Twins
