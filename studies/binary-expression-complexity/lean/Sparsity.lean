import Coding
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace Campbell
open scoped Classical


variable {b d m M n c K : ℕ}

def pad (hb : 2≤b) (t : Trace b) (h : (code hb t).length ≤ K) :
    List.Vector (Fin b) K :=
  ⟨code hb t ++ List.replicate (K-(code hb t).length) (low hb),by simp [Nat.add_sub_of_le h]⟩

theorem pad_inj {hb : 2≤b} {t w : Trace b}
    {ht : (code hb t).length ≤ K} {hw : (code hb w).length ≤ K}
    (he : pad hb t ht=pad hb w hw) : t=w :=
  (code_prefix hb (congrArg Subtype.val he)).1

theorem code_count (hb : 2≤b) (S : Finset ℕ)
    (h : ∀ n∈S, ∃ t : Trace b, t.value=n ∧ (code hb t).length ≤ K) :
    S.card ≤ b^K := by
  have hu (a : S) := h a.val a.property
  choose t he ht using hu
  let f (a : S) := pad hb (t a) (ht a)
  have hf : Function.Injective f := by
    intro a e ha
    have hte : t a=t e := pad_inj ha
    exact Subtype.ext ((he a).symm.trans ((congrArg Trace.value hte).trans (he e)))
  have hh := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_congr (Equiv.vectorEquivFin _ _),
    Fintype.card_pi_const,Fintype.card_fin] at hh
  exact hh

def Short (b d n : ℕ) : Prop :=
  cost b n ≤ Nat.log b n + Nat.log b n / (100*d)

theorem short_code (hd : Safe b d) (hM : 50 ≤ M) (hn : 0<n)
    (hm : Nat.log b n ≤ M) (hs : Short b d n) :
    ∃ t : Trace b, t.value=n ∧ (code hd.two t).length ≤ 3*M/4 := by
  have hb := hd.two
  have hp := hd.pos
  obtain ⟨t,r,he,hl,ht,hr⟩ := description (optimal (b:=b) (by omega) hn) hd
    (Nat.pow_log_le_self b hn.ne')
  have h1 := code_length hb t
  unfold Short at hs
  have hv : (Nat.log b n/(100*d))*d*100 ≤ Nat.log b n := by
    rw [mul_assoc,mul_comm d 100]
    exact Nat.div_mul_le_self _ _
  have hz := Nat.mul_le_mul_right d hs
  rw [add_mul] at hz
  have hh := Nat.mul_le_mul_left (Nat.log b n/(100*d)) (show 1 ≤ d from hp)
  rw [mul_one] at hh
  exact ⟨t,he,by omega⟩

theorem sparse (hd : Safe b d) (hM : 50≤M) (S : Finset ℕ)
    (hS : ∀ n∈S, 0<n ∧ Nat.log b n ≤ M ∧ Short b d n) :
    S.card ≤ b^(3*M/4) := by
  apply code_count hd.two
  intro n hn
  obtain ⟨h1,h2,h3⟩ := hS n hn
  exact short_code hd hM h1 h2 h3

def exceptions (b d N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (Short b d)

theorem exception_bound (hd : Safe b d) (hN : b^50 ≤ n) :
    (exceptions b d n).card ≤ b^(3*Nat.log b n/4) := by
  apply sparse hd (Nat.le_log_of_pow_le hd.two hN)
  intro k hk
  obtain ⟨hu,h⟩ := Finset.mem_filter.mp hk
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hu
  exact ⟨hl,Nat.log_monotone hr,h⟩

theorem power_saving (hd : Safe b d) (hN : b^50 ≤ n) :
    (exceptions b d n).card ^ 4 ≤ n^3 := by
  have hb := hd.two
  have hn : 0<n := lt_of_lt_of_le (by positivity) hN
  apply le_trans (Nat.pow_le_pow_left (exception_bound hd hN) 4)
  rw [← pow_mul]
  exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self _ _))
    (by rw [mul_comm, pow_mul];exact Nat.pow_le_pow_left (Nat.pow_log_le_self b hn.ne') _)

end Campbell
