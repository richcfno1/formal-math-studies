import Trace

/-! Integer estimates for the two family operations. -/

namespace Spectrum

open Finset

def Possible (u : Bool) (n m r : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (F : Finset (Finset α)),
    Fintype.card α = n ∧ F.card = m ∧ Profile u F r

def Built (u : Bool) (n m r k : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (F : Finset (Finset α)),
    Fintype.card α = n ∧ F.card = m ∧ Stable u F r k

variable {u : Bool} {n m r b c k s : ℕ}

theorem Possible.square (h : Possible u n m r) : Possible u (2*n) (m*m) (r*m) := by
  obtain ⟨α,_,_,F,rfl,rfl,hF⟩ := h
  exact ⟨α ⊕ α, inferInstance, inferInstance, Spectrum.square F,
    by rw [Fintype.card_sum,two_mul], square_card F, hF.square⟩

theorem Built.possible (h : Built u n m r k) : Possible u n m r := by
  obtain ⟨α,_,_,F,hn,hm,hF⟩ := h
  exact ⟨α,_,_,F,hn,hm,hF.reg⟩

theorem Possible.pad (h : Possible u n m r) (hn : 0 < n) (hs : (k+2)*n ≤ s) :
    Built u s (m+s) (r+1) k := by
  obtain ⟨α,_,_,F,rfl,rfl,hF⟩ := h
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hs
  let β := (Fin (k+2) × α) ⊕ Fin t
  let π : β → α := Sum.elim Prod.snd (fun _ => x)
  have ht : Thick π k := by
    intro a
    refine ⟨fun i => Sum.inl (i,a), ?_, fun _ => rfl⟩
    intro i j e
    exact congrArg Prod.fst (Sum.inl.inj e)
  have hc : Fintype.card β = (k+2)*Fintype.card α + t := by
    simp [β,Fintype.card_sum,Fintype.card_prod]
  have hr : k < Fintype.card β := by
    have := Nat.mul_le_mul_left (k+2) hn
    omega
  obtain ⟨hf,hc'⟩ := stable_pad hF ht hr
  exact ⟨β,_,_,Spectrum.pad π F,hc,hc'.trans (congrArg _ hc),hf⟩

/-- Squaring doubles the ground size and multiplies the strict integer gap
by the old row count, which is at least four after one initial square. -/
theorem Possible.grow (h : Possible u n m r) (hm : 4 ≤ m) (hg : c*m < b*r) (t : ℕ) :
    ∃ w M R, 0 < w ∧ 4 ≤ M ∧ Possible u (w*n) M R ∧ c*M + (t+1)*w ≤ b*R := by
  induction t with
  | zero => exact ⟨1,m,r,by decide,hm,by simpa,by simp; omega⟩
  | succ t ih =>
    obtain ⟨u,M,R,hu,hM,hF,hg'⟩ := ih
    refine ⟨2*u,M*M,R*M,by omega,by nlinarith,?_,?_⟩
    · rw [mul_assoc]
      exact hF.square
    · calc
        _ ≤ (c*M+(t+1)*u)*M := by
          have h1 := Nat.mul_le_mul_left ((t+1)*u) hM
          nlinarith
        _ ≤ b*(R*M) := by rw [← mul_assoc b]; exact Nat.mul_le_mul_right _ hg'

theorem Possible.margin (h : Possible u n m r) (hn : 0 < n) (hm : 2 ≤ m)
    (hg : c*m < b*r) (B : ℕ) :
    ∃ N M R, 0 < N ∧ Possible u N M R ∧ c*M + B*N ≤ b*R := by
  have hsq : c*(m*m) < b*(r*m) := by
    rw [← mul_assoc, ← mul_assoc b]
    exact Nat.mul_lt_mul_of_pos_right hg (by omega)
  obtain ⟨u,M,R,hu,_,hF,he⟩ :=
    h.square.grow (by nlinarith) hsq (B*(2*n))
  refine ⟨u*(2*n),M,R,Nat.mul_pos hu (by omega),hF,?_⟩
  nlinarith

/-- Each intermediate round adds one omission per point. The last round
spends the remaining rows and guarantees the prescribed deletion radius. -/
theorem Possible.rounds (h : Possible u n m r) (hn : 0 < n) (z : ℕ)
    (hs : (k+2)*4^z*n ≤ s) : ∃ N, Built u N (m+s) (r+z+1) k := by
  induction z generalizing n m r s with
  | zero =>
    simp only [pow_zero,mul_one] at hs
    exact ⟨s,h.pad hn hs⟩
  | succ z ih =>
    have h1 : 1 ≤ (k+2)*4^z := Nat.mul_pos (by omega) (by apply Nat.pow_pos; decide)
    have h2 := Nat.mul_le_mul_right n h1
    rw [pow_succ] at hs
    have h3 : 2*n + (k+2)*4^z*(2*n) ≤ s := by nlinarith
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 2*n ≤ s by omega)
    have h4 := (h.pad hn (k := 0) (s := 2*n) (by simp)).possible
    obtain ⟨N,hN⟩ := ih h4 (by omega) (s := t) (by omega)
    rw [ht, ← add_assoc, show r + (z+1) = r+1+z by omega]
    exact ⟨N,hN⟩

/-- Adjust the minimum number of omissions to a multiple of c. -/
theorem Possible.exact (h : Possible u n m r) (hn : 0 < n) (hm : 2 ≤ m)
    (hc : 0 < c) (hg : c*m < b*r) (k : ℕ) :
    ∃ N M R, Built u N M R k ∧ c*M = b*R := by
  obtain ⟨N,M,R,hN,hF,he⟩ := h.margin hn hm hg (c*((k+2)*4^c))
  let z := c - (R%c) - 1
  have hz : z ≤ c := by unfold z; omega
  have hdiv : R+z+1 = c * (R/c + 1) := by
    have ht := Nat.mod_add_div R c
    have hu := Nat.mod_lt R hc
    rw [mul_add, mul_one]
    unfold z
    omega
  let T := b * (R/c + 1)
  have ht : c*T = b*(R+z+1) := by rw [hdiv]; unfold T; ring
  have hle : M + (k+2)*4^c*N ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hc
    rw [ht, mul_add c M, ← mul_assoc c ((k+2)*4^c) N]
    exact he.trans (Nat.mul_le_mul_left b (show R ≤ R+z+1 by omega))
  obtain ⟨s,hM⟩ := Nat.exists_eq_add_of_le (show M ≤ T by omega)
  have hs : (k+2)*4^z*N ≤ s := by
    apply le_trans _ (show (k+2)*4^c*N ≤ s by omega)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hz))
  obtain ⟨N',hN'⟩ := hF.rounds hN z hs
  exact ⟨N',M+s,R+z+1,hN',by rw [← hM]; exact ht⟩

end Spectrum
